#!/usr/bin/env python3
"""Finite charged-port machine for the PA addition experiment, Python 3.10+.

Run: python3 pa_meter.py
     python3 pa_meter.py --n 100 --batch 1 --detail
     python3 pa_meter.py --test
     python3 pa_meter.py --audit
All algorithm code below is compiled to fixed-size instructions. The host
only assembles, meters, runs the machine and reports results.
"""
from __future__ import annotations
import argparse
import ast
import textwrap
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction

# Separate ROM and RAM. Each instruction has one opcode/flags word and
# three operand words. Flags for immediates sit in the opcode word.
# No instruction knows what a term, axiom, proof or induction is.
OPS = {ast.Add:'add',ast.Sub:'sub',ast.Eq:'eq',ast.NotEq:'ne',
       ast.Lt:'lt',ast.LtE:'le',ast.Gt:'gt',ast.GtE:'ge'}
IMM = lambda n: -1-n  # Python representation of the immediate flag
PORTS = ('boot','fetch','data','proof')
class Rejected(Exception):
    pass


class Assembler:
    """Restricted assignment, indirect RAM access, loops, branches and I/O."""
    def __init__(self,source):
        self.vars = {}
        self.code = []
        self.tag = 'init'
        self.block(ast.parse(source).body)
        self.put('halt')
        if len(self.vars)>=256:
            raise ValueError('static data overlaps array')

    def var(self,name):
        return self.vars.setdefault(name,len(self.vars))

    def put(self,op,a=0,b=0,d=0):
        self.code.append((op,a,b,d,self.tag))
        return len(self.code)-1

    def temp(self):
        t=self.var('_tmp'+str(self.free))
        self.free+=1
        return t

    def expr(self,e,out=None):
        if isinstance(e,ast.Name):
            v=self.var(e.id)
        elif isinstance(e,ast.Constant) and type(e.value)==int and e.value>=0:
            v=IMM(e.value)
        else:
            d=self.temp() if out is None else out
            if isinstance(e,ast.BinOp):
                self.put(OPS[type(e.op)],self.expr(e.left),self.expr(e.right),d)
            elif isinstance(e,ast.Compare) and len(e.ops)==1:
                self.put(OPS[type(e.ops[0])],self.expr(e.left),
                         self.expr(e.comparators[0]),d)
            elif isinstance(e,ast.Subscript) and e.value.id=='a':
                self.put('load',self.expr(e.slice),0,d)
            elif isinstance(e,ast.Call) and e.func.id=='read':
                self.put('read',0,0,d)
            else:
                raise ValueError(ast.dump(e))
            return d
        if out is not None:
            self.put('mov',v,0,out)
            return out
        return v

    def patch(self,i):
        op,a,b,_,tag=self.code[i]
        self.code[i]=(op,a,b,len(self.code),tag)

    def block(self,body):
        for s in body:
            self.free=0
            if isinstance(s,ast.Assign):
                t,=s.targets
                if isinstance(t,ast.Name):
                    self.expr(s.value,self.var(t.id))
                elif isinstance(t,ast.Subscript) and t.value.id=='a':
                    self.put('store',self.expr(t.slice),self.expr(s.value))
                else:
                    raise ValueError(ast.dump(s))
            elif isinstance(s,(ast.While,ast.If)):
                start=len(self.code)
                test=self.expr(s.test)
                branch=self.put('bz',test)
                self.block(s.body)
                if isinstance(s,ast.While):
                    self.put('jmp',d=start)
                if s.orelse:
                    assert isinstance(s,ast.If)
                    jump=self.put('jmp')
                    self.patch(branch)
                    self.block(s.orelse)
                    self.patch(jump)
                else:
                    self.patch(branch)
            elif isinstance(s,ast.Expr) and isinstance(s.value,ast.Call):
                fname=s.value.func.id
                arg,=s.value.args
                if fname=='phase':
                    self.tag=arg.value   # reporting metadata, not program state
                else:
                    assert fname in ('emit','check')
                    self.put(fname,self.expr(arg))
            else:
                raise ValueError(ast.dump(s))


@dataclass
class Run:
    trace: dict
    words: list
    steps: int
    code: int
    def by_port(self):
        return {k:sum(t[i] for t in self.trace.values()) for i,k in enumerate(PORTS)}
    def total(self):
        return sum(self.by_port().values())


def run(program,n,batch,word=16,tape=None):
    """Port counts in words. All code is paid once even when a branch is unused.
    Boot: ROM 4 per instruction and 2 words of task parameters.
    Fetch: one PC and four instruction words.
    RAM: one address and one word per read/write. Nonvolatile RAM, no rent.
    Tape: one word on enqueue and one word on dequeue.
    """
    bound=1<<word
    if not (1<=n<=1024 and 1<=batch<=1024 and n+batch<=2049):
        raise ValueError('input outside published range')
    code=program.code
    assert len(code)<bound and word>=16
    assert all(-bound<=x<bound for op,a,b,d,_ in code for x in (a,b,d))
    ram=[None]*512
    ram[program.vars['n']]=n
    ram[program.vars['batch']]=batch
    trace={'boot':[4*len(code)+2,0,0,0]}
    for row in code:
        trace.setdefault(row[-1],[0,0,0,0])
    pos=pc=steps=0
    sink=[]
    while True:
        op,x,y,z,tag=code[pc]
        cost=trace[tag]
        cost[1]+=5
        steps+=1
        pc+=1
        if op=='halt':
            break
        if op=='jmp':
            pc=z
            continue
        if op=='read':
            if tape is None or pos==len(tape):
                raise Rejected('premature end')
            value=tape[pos]
            pos+=1
            cost[3]+=1
        else:
            if x<0:
                a=-x-1
            else:
                cost[2]+=2
                a=ram[x]
                if a is None: raise ValueError('uninitialized RAM')
            if op=='bz':
                if not a: pc=z
                continue
            if op=='emit':
                sink.append(a)
                cost[3]+=1
                continue
            if op=='check':
                if not a: raise Rejected('false assertion')
                continue
            if op=='load':
                if a>=256: raise Rejected('array index')
                value=ram[256+a]
                cost[2]+=2
            elif op=='mov':
                value=a
            else:
                if y<0:
                    b=-y-1
                else:
                    cost[2]+=2
                    b=ram[y]
                    if b is None: raise ValueError('uninitialized RAM')
                if op=='store':
                    if a>=256: raise Rejected('array index')
                    z=256+a
                    value=b
                elif op=='add': value=a+b
                elif op=='sub': value=a-b
                elif op=='lt': value=int(a<b)
                elif op=='le': value=int(a<=b)
                elif op=='gt': value=int(a>b)
                elif op=='ge': value=int(a>=b)
                elif op=='eq': value=int(a==b)
                elif op=='ne': value=int(a!=b)
                else: raise ValueError(op)
        if value is None or not 0<=value<bound:
            raise Rejected('overflow or absent value')
        ram[z]=value
        cost[2]+=2
    if tape is not None and pos!=len(tape):
        raise Rejected('trailing proof data')
    return Run(trace,sink,steps,len(code))


def ind(source,amount=4):
    return textwrap.indent(source,' '*amount)


# Universal proof obligations for the *given* templates L0 and LS, not
# pre-vetted rules. Both prover and verifier have to run the proof.
# Prefix token 0=zero, 1=successor, 2=addition, 3=x, 4=y.
# The failed induction on x in LS has an irreducible unequal base case.
GOALS=[('+00','0'),('+0sx','sx'),('+sx0','s+x0'),('+sxsy','s+xsy')]
FAILED=('+s0y','s+0y')


def seed(t1,t2,kind):
    result='kind = %d\n'%kind
    for i,t in enumerate([t1,t2]):
        result+='a[%d] = %d\n'%(64+i,len(t))
        for j,ch in enumerate(t):
            result+='a[%d] = %d\n'%(i*16+j,'0s+xy'.index(ch))
    return result


def select():
    result=''
    for k,pair in enumerate(GOALS+[FAILED]):
        result+='if branch == %d:\n'%k+ind(seed(*pair,k))
    return result


# A primitive syntactic step specified by a position. For R0 and RS,
# locate end of first argument by counting outstanding prefix slots.
ACTION="""ok = 0
if a[base + i] == 2:
    j = i + 1
    todo = 1
    while todo > 0:
        check(j < size)
        ch = a[base + j]
        if ch == 2:
            todo = todo + 1
        else:
            if ch != 1:
                todo = todo - 1
        j = j + 1
    check(j < size)
    if a[base + j] == 0:
        h = i
        while h < j - 1:
            a[base + h] = a[base + (h + 1)]
            h = h + 1
        while h < size - 2:
            a[base + h] = a[base + (h + 2)]
            h = h + 1
        size = size - 2
        ok = 1
    else:
        if a[base + j] == 1:
            h = j
            while h > i:
                a[base + h] = a[base + (h - 1)]
                h = h - 1
            a[base + i] = 1
            ok = 1
        else:
            if kind == 1:
                if a[base + j] == 3:
                    if a[base + (i + 1)] == 0:
                        a[base + i] = 3
                        h = i + 1
                        while h < size - 2:
                            a[base + h] = a[base + (h + 2)]
                            h = h + 1
                        size = size - 2
                        ok = 1
            if kind == 3:
                if a[base + j] == 4:
                    if a[base + (i + 1)] == 1:
                        if a[base + (i + 2)] == 3:
                            a[base + i] = 1
                            a[base + (i + 1)] = 2
                            ok = 1
"""


def induction(verify):
    # Unknown trace: scan for redexes in the prover. Verify only transmitted
    # positions with the fixed induction hypothesis, never a schema instance.
    if verify:
        init='branch = 0\n'
        scan='''i = read()
while i != 15:
    check(i < size)
'''+ind(ACTION)+'''    check(ok == 1)
    i = read()
'''
    else:
        init='branch = 4\n'
        scan='''i = 0
while i < size:
'''+ind(ACTION)+'''    if ok == 1:
        if branch != 4:
            emit(i)
        i = 0
    else:
        i = i + 1
if branch != 4:
    emit(15)
'''
    common=select()+'''base = 0
side = 0
while side < 2:
    size = a[64 + side]
'''+ind(scan)+'''    a[64 + side] = size
    side = side + 1
    base = base + 16
equal = a[64] == a[65]
i = 0
while i < a[64]:
    if equal:
        if a[i] != a[16 + i]:
            equal = 0
    i = i + 1
'''
    if verify:
        common+='check(equal)\nbranch = branch + 1\n'
    else:
        common+='''if branch == 4:
    check(equal == 0)
    branch = 0
else:
    check(equal)
    branch = branch + 1
'''
    return "phase('induction')\n"+init+'while branch != 4 + 1:\n'+ind(common+'''if branch == 4:
    branch = 5
''')

# Raw step 0: right zero. 1: right successor. 2,3: proved left rules.
# 4+i: invoke the i-th doubling lemma. Derivations operate on a F-chain:
#    F^m(S^r 0),  F(x)=1+x.  Position is implicit in the proof grammar.
# The verifier accepts only the sound, specified chains, not arbitrary PA.
def simple(mode,verify):
    def token(t):
        if verify:
            return 'check(read() == '+t+')\n'
        return 'emit('+t+')\n'
    if mode==0:
        body='''r = 1
while r <= size:
    j = 0
    while j < r:
'''+ind(token('1'),8)+'''        j = j + 1
'''+ind(token('0'))+'''    r = r + 1
'''
    else:
        body='''r = 0
while r < size:
'''+ind(token('3')+token('2'))+'''    r = r + 1
'''
    return """phase('apply')
size = n
while size < n + batch:
"""+ind(body)+'''    size = size + 1
'''


def blocks(verify,literal):
    def token(t):
        return ('check(read() == '+t+')\n') if verify else ('emit('+t+')\n')
    # Optional full common encoding of F^k(z) and S^k(z). In both cases
    # the verifier reconstructs and retains the exponent of every rule.
    statement=''
    if literal:
        statement='''j = 0
while j < width:
'''+ind(token('2')+token('1')+token('0'))+'''    j = j + 1
'''+token('5')+'''j = 0
while j < width:
'''+ind(token('1'))+'''    j = j + 1
'''+token('5')
    build="""phase('build')
width = 1
levels = 0
while width < n + batch:
"""+ind(statement)+'''    if levels == 0:
'''+ind(token('3')+token('2'),8)+'''    else:
'''+ind(token('3 + levels')*2,8)+'''        check(width == a[80 + (levels - 1)] + a[80 + (levels - 1)])
    a[80 + levels] = width
    width = width + width
    levels = levels + 1
'''
    use="""phase('apply')
size = n
while size < n + batch:
    left = size
    level = levels
    while level > 0:
        level = level - 1
        block = a[80 + level]
        if block <= left:
"""+ind(token('4 + level'),12)+'''            left = left - block
    check(left == 0)
    size = size + 1
'''
    return build+use


MODES=('R','L','D','E')
def prover(mode):
    k=MODES.index(mode)
    body=simple(k,False) if k<2 else blocks(False,k==3)
    return Assembler('emit('+str(k)+')\n'+(induction(False) if k else '')+body)


def verifier():
    body='''mode = read()
check(mode < 4)
if mode != 0:
'''+ind(induction(True))
    for k in range(4):
        body+='if mode == '+str(k)+':\n'
        body+=ind(simple(k,True) if k<2 else blocks(True,k==3))
    return Assembler(body)


P={m:prover(m) for m in MODES}
V=verifier()


def measure(mode,n,batch=1,word=16):
    p=run(P[mode],n,batch,word)
    v=run(V,n,batch,word,p.words)
    return p,v


def sum_port(p,v):
    return {k:p.by_port()[k]+v.by_port()[k] for k in PORTS}


def bits(p,v,word=16):
    return word*(p.total()+v.total())


def expanded_count(mode,n,batch):
    if mode=='R':
        return sum(k*(k+3)//2 for k in range(n,n+batch))
    if mode=='L':
        return 10+sum(2*k for k in range(n,n+batch))
    top=n+batch-1
    return 10+2*top.bit_length()+sum(bin(k).count('1') for k in range(n,n+batch))


def test():
    checks=neg=0
    for m in MODES:
        for n,b in [(1,1),(2,1),(3,5),(10,1),(31,2),(32,1),(100,1)]:
            p,v=measure(m,n,b)
            assert v.by_port()['proof']==p.by_port()['proof']==len(p.words)
            # Four equalities with two delimiters each. The two induction
            # nodes count as abstract steps but have no extra opcode.
            length=1+expanded_count(m,n,b)
            if m!='R': length+=8-2
            if m=='E':
                h=(n+b-1).bit_length()
                length+=4*((1<<h)-1)+2*h
            assert length==len(p.words)
            assert all(x>=0 for x in sum_port(p,v).values())
            checks+=1
            if n<=10:
                mutations=[p.words[:-1],p.words+[0]]
                for j in range(len(p.words)):
                    bad=p.words.copy()
                    bad[j]=255
                    mutations.append(bad)
                for bad in mutations:
                    try:
                        run(V,n,b,tape=bad)
                    except Rejected:
                        neg+=1
                    else:
                        raise AssertionError('accepted damaged certificate')
    print('verified',checks,'rejected damaged',neg)


def report(n,b,detailed=False):
    for m in MODES:
        p,v=measure(m,n,b)
        print('n',n,'batch',b,m,'logical',expanded_count(m,n,b),
              'bits',bits(p,v),'proof words',len(p.words),
              'VM ops',p.steps+v.steps)
        if detailed:
            print('  bits per port', {k:16*q for k,q in sum_port(p,v).items()})
            for who,o in [('P',p),('V',v)]:
                print(' ',who,'ROM ops',o.code, 'bits by phase',
                      {k:16*sum(q) for k,q in o.trace.items() if sum(q)})



def audit():
    """Comparative statics. All candidates see the same verifier and input."""
    def flows(n,b=1):
        return {m:tuple(16*x for x in sum_port(*measure(m,n,b)).values()) for m in MODES}
    def price(f,weights):
        return sum(a*b for a,b in zip(f,weights))
    cases = [flows(n) for n in range(1,101)]
    for w in [(1,1,1,1),(2,1,1,1),(1,1,2,1),(1,2,1,1),(1,1,1,8),(1,1,1,32)]:
        starts=[]
        for n,fs in enumerate(cases,1):
            winner=min(MODES,key=lambda m:price(fs[m],w))
            if not starts or starts[-1][1]!=winner:
                starts.append((n,winner))
        print('weights',w,'first n of each winning run',starts)
    stable=[]
    for n,fs in enumerate(cases,1):
        base=[min(row) for row in zip(*fs.values())]
        worst={m:max(Fraction(x,y) for x,y in zip(v,base)) for m,v in fs.items()}
        choice=min(MODES,key=lambda m:worst[m])
        if not stable or stable[-1][1]!=choice:
            stable.append((n,choice))
    print('minimax first n of each winning run',stable)
    print('worst ratios at n=100',worst)
    assert worst['D']==Fraction(713,445)
    for n in (21,27,100):
        print(n,cases[n-1])
    for m in ('L','D'):
        assert all(x<y for x,y in zip(cases[-1][m],cases[-1]['E']))
    for b in (1,2,3,4,5,10,25):
        print('batch beginning 10, count',b, {m:sum(c) for m,c in flows(10,b).items()})
    # The cold ROM and RAM counts do not depend on Python object sizes.
    for m in MODES:
        p,v=measure(m,100)
        w,q=measure(m,100,word=32)
        assert bits(w,q,32)==2*bits(p,v)
    # Ablate the initial unsuccessful inductive variable, recompiling the
    # controller and charging its own image. The remaining solver is fixed.
    for m in MODES[1:]:
        k=MODES.index(m)
        body=simple(k,False) if k<2 else blocks(False,k==3)
        no_miss=induction(False).replace('branch = 4\n','branch = 0\n',1)
        a=Assembler('emit('+str(k)+')\n'+no_miss+body)
        p,v=measure(m,100)
        alt=run(a,100,1)
        assert alt.words==p.words
        print(m,'removed failed attempt, bits saved',bits(p,v)-bits(alt,v))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--n',type=int)
    ap.add_argument('--batch',type=int,default=1)
    ap.add_argument('--detail',action='store_true')
    ap.add_argument('--test',action='store_true')
    ap.add_argument('--audit',action='store_true')
    args=ap.parse_args()
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    if args.audit:
        audit()
    elif args.test:
        test()
    else:
        for n in ([args.n] if args.n is not None else [1,5,10,20,50,100]):
            report(n,args.batch,args.detail)

"""Five finite tasks. Python 3.9+, standard library only.
Run as 'python3 krl_bench.py --out results.csv'. The numbered flags are
knowledge, online reasoning, and persistent updating. No agent labels enter
the task rules. All outcome costs use executable paths including failed guesses.
"""
import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product

FLAGS = tuple(product((0,1), repeat=3))
TYPES = {(1,0,0):"Memory", (0,1,0):"Computation", (0,0,1):"Learner", (1,1,1):"Integrated"}
NAMES = ("Peano","Series","Hidden","Shift","Algebra","Matched")
def bitstr(z): return ''.join(map(str,z))

# Trial ledger returns (initialization including training, frozen test cost,
# online test cost). The latter two are alternative runs of the same workload.
# PA: one zero multiplication step, b unfolds, b additions. Scan every lemma
# once per problem. The cheapest applicable right suffix may be reused.
def write_lemma(book, a):
    price = len(book)
    if a not in book:
        price += a+1-max([0]+[i for i in book if i<=a])
        book.append(a)
    return price

def pa_header(z):
    k,r,l=z
    bank=[]
    fee=sum(z)
    if k: fee += write_lemma(bank,2)
    if l:
        observed_addend = 3   # training multiplication 3*1, never a test
        fee += 1 + write_lemma(bank,observed_addend)
    return fee,bank

def multiply(a,b,bank,r):
    base=max([0]+[i for i in bank if i<=a])
    price=len(bank)+1
    t=a-base+1
    local=False
    if r and t>1 and b>=2:
        price+=3  # product, sum, comparison
        local=(t+b < b*t)
        if local: price+=t
    x=0
    for _ in range(b):
        price+=1
        if local:
            x+=a
            price+=1
        else:
            for _ in range(a-base):
                x+=1
                price+=1
            x+=base
            price+=1
    assert x==a*b
    return price

PA_GRID=tuple(product(range(1,11),range(2,11)))
PA_TIE=((2,3),(3,8))
def peano(z,tasks=PA_GRID):
    fee,bank=pa_header(z)
    total=sum(multiply(a,b,bank,z[1]) for a,b in tasks)
    return fee,total,total

# AP. The solver language supplies the linear-in-(a,d) Newton basis.
# Examples are public labels. The loader checks initial value and the
# forward-difference identity of the fitted polynomial, not only training fit.
def ap_gold(n,a,d):
    return sum(a+i*d for i in range(n))
def fit(samples):
    # No target formula or test values are available to this routine.
    fee=0
    coeff=[]
    for sample in samples:
        row=list(sample)
        fee+=len(row)
        c=[]
        while row:
            c.append(row[0])
            fee+=len(row)-1
            row=[y-x for x,y in zip(row,row[1:])]
        coeff.append(c)
    return coeff,fee

def compile_fit(coeff):
    # Generate an arithmetic circuit from all nonzero coefficients.
    # Registers 0,1,2 hold n,a,d. Constants use immediate operands.
    code=[]
    def emit(op,i,j):
        code.append((op,i,j))
        return len(code)+2
    acc=None
    for col,poly in enumerate(coeff):
        for j,w in enumerate(poly):
            if w==0: continue
            v=col+1
            if j:
                t=0
                for h in range(1,j):
                    t=emit('mul',t,emit('sub_const',0,h))
                    t=emit('div_const',t,h+1)
                v=emit('mul',v,t)
            if w!=1: v=emit('mul_const',v,w)
            acc=v if acc is None else emit('add',acc,v)
    return code,acc

def execute(expr,n,a,d):
    code,last=expr
    reg=[n,a,d]
    for op,i,j in code:
        if op=='mul': reg.append(reg[i]*reg[j])
        elif op=='add': reg.append(reg[i]+reg[j])
        elif op=='mul_const': reg.append(reg[i]*j)
        elif op=='sub_const': reg.append(reg[i]-j)
        elif op=='div_const':
            assert reg[i]%j==0
            reg.append(reg[i]//j)
        else: raise ValueError(op)
    return reg[last] if last is not None else 0

def check_recurrence(coeff):
    # F(0)=0 and F(n+1)-F(n)=a+n*d. Equality of Newton coefficients
    # checks the polynomial recurrence for all n, independently of the fit.
    return all(w[0]==0 and w[1:]==rhs for w,rhs in
               zip(coeff,([1,0,0,0],[0,1,0,0])))

def discover():
    labels=[[ap_gold(n,a,d) for n in range(5)] for a,d in [(1,0),(0,1)]]
    coeff,fee=fit(labels)
    assert check_recurrence(coeff)
    circuit=compile_fit(coeff)
    return circuit,fee+10+len(circuit[0])

def fast_series(n,a,d):
    # Compose transitions (length, displacement, sum when start=0)
    # using binary powering. One bit inspection, five arithmetic ops per join.
    def join(p,q):
        h,u,v=p
        j,w,t=q
        return h+j,u+w,v+t+j*u
    cur=(1,d,0)
    agg=(0,0,0)
    left=n
    price=0
    while left:
        price+=1
        if left%2:
            agg=join(agg,cur)
            price+=5
        left//=2
        if left:
            cur=join(cur,cur)
            price+=5
    return n*a+agg[2],price+2

AP_GRID=tuple((n,1+n%7,1+n%5) for n in range(16,48))
def series(z):
    k,r,l=z
    fee=sum(z)
    expr=None
    if k:
        fee+=6 # six installed operations: 2*a, n-1, times d, add, times n, half
    elif l:
        expr,price=discover()
        fee+=price
    cost=0
    for n,a,d in AP_GRID:
        if k:
            v=n*(2*a+(n-1)*d)//2
            cost+=6
        elif expr is not None:
            v=execute(expr,n,a,d)
            cost+=len(expr[0])
        elif r:
            v,price=fast_series(n,a,d)
            cost+=price
        else:
            v=a
            term=a
            for _ in range(1,n):
                term+=d
                v+=term
                cost+=2
        assert v==ap_gold(n,a,d)
    return fee,cost,cost

# Binary labels. All agents see the same original calibration archive.
# Paying for a reusable index of the 99 spokes is mandatory if accessed.
# The K agent has a reusable 3-input parity table (8 paid entries).
# R recomputes the bit on demand by testing the zero hypothesis.
# L can save an inferred bit. Any saved stale bit can be repaired from
# a failed verified submission. All policies must submit a correct answer.
PAIRS=tuple((i,j) for i,j in combinations(range(1,100),2) if (i,j)!=(1,2))
TEST_PAIRS=tuple(PAIRS[(47*x+37)%len(PAIRS)] for x in range(100))
assert len(set(TEST_PAIRS))==100
def binary_run(z,changes,d0,complement,online,record=False):
    k,r,l=z
    # The deterministic sequence makes correctness reproducible. A paired
    # initial polarity makes first-guess risk exact, independently of spokes.
    s={i: ((i*i+3*i+7)//5)%2 for i in range(1,100)}
    if complement: s={i:1-v for i,v in s.items()}
    tag=s[1]^s[2]^d0
    table={(i,j,t):i^j^t for i,j,t in FLAGS} if k else {}
    fee=sum(z)+len(table)+(len(s) if any(z) else 0)
    cached=None
    if l:
        if k:
            cached=table[s[1],s[2],tag]
            fee+=4 # 2 history reads, one lookup, one write. tag in input
        else:
            cached=s[1]^s[2]^tag
            fee+=5
    phase=d0
    cost=0
    log=[]
    for t,(i,j) in enumerate(TEST_PAIRS,1):
        if t in changes: phase^=1
        truth=s[i]^s[j]^phase
        start=cost
        if cached is not None:
            guess=table[s[i],s[j],cached] if k else s[i]^s[j]^cached
            cost+=4 if k else 5   # three reads + lookup or two XORs
        elif k:
            q=table[s[1],s[2],tag]
            guess=table[s[i],s[j],q]
            cost+=7  # 5 raw reads, 2 lookups
        elif r:
            q=int((s[1]^s[2])!=tag)
            guess=s[i]^s[j]^q
            cost+=9 # 5 reads, xor, compare, xor, xor
        else:
            guess=0
        cost+=20
        error=guess!=truth
        if error:
            guess=1-guess
            cost+=20
            if online and cached is not None:
                cached ^= 1
                cost+=2 # invalidate by toggling and writing corrected bit
        assert guess==truth
        if record: log.append((t,phase,error,cost-start,cached))
    return fee,cost,log

def binary(z,changes=()):
    fs=[]; fr=[]; on=[]
    for d0,comp in product((0,1),repeat=2):
        a,b,_=binary_run(z,changes,d0,comp,False)
        a2,c,_=binary_run(z,changes,d0,comp,True)
        assert a==a2
        fs.append(a); fr.append(b); on.append(c)
    return tuple(F(sum(q),len(q)) for q in (fs,fr,on))

# Unknown formally presented bijection on six symbols. Fresh namespace in
# every world. Only five of six rules f(i) = p[i] are supplied. The sixth
# is forced by the bijection axiom. Goal: furnish a chain for f^k(i).
def infer_missing(rows):
    remaining=set(range(6))
    for _,y in rows: remaining.remove(y)
    assert len(remaining)==1
    return next(iter(remaining))

def make_index(rows):
    memo={i:y for i,y in rows}
    memo[5]=infer_missing(rows)
    return memo, 5+5+5+1+1 # read, install, remove, isolate, install inferred
def linear_rule(rows,x):
    cost=0
    for i,y in rows:
        cost+=1
        if x==i: return y,cost
    return infer_missing(rows),cost+5+1

def ax_world(z,pi):
    k,r,l=z
    # The carried library uses a disjoint typed signature. Nothing from
    # it is accepted as a fact in this environment.
    old_rules={("old",i):("old",(i+1)%6) for i in range(6)} if k else {}
    fee=sum(z)+len(old_rules)
    rows=tuple(enumerate(pi[:5]))
    saved=None
    if l:
        saved,init=make_index(rows)
        fee+=init
    cost=0
    for src,power in product(range(6),range(2,8)):
        memo=saved
        if r and memo is None:
            memo,v=make_index(rows)
            cost+=v
        x=src
        for _ in range(power):
            if memo is None:
                y,t=linear_rule(rows,x)
                cost+=t
            else:
                y=memo[x]
                cost+=1
            assert y==pi[x]
            x=y
            cost+=1 # verified rule emission
    return fee,cost,cost
def axioms(z):
    stats=Counter(ax_world(z,p) for p in permutations(range(6)))
    assert sum(stats.values())==720
    return tuple(F(sum(row[i]*n for row,n in stats.items()),720) for i in range(3))

SUITE=(peano,series,binary,lambda z:binary(z,(41,81)),axioms,lambda z:peano(z,PA_TIE))

def third(f):
    return sum((-1)**(3-sum(z))*f[z] for z in FLAGS)

def envelope(f):
    return {z:max(f[y] for y in FLAGS if all(a<=b for a,b in zip(y,z))) for z in FLAGS}

def record_sets(v):
    return [z for z in FLAGS if all(v[y]<v[z] for y in FLAGS
            if y!=z and all(a<=b for a,b in zip(y,z)))]

def envelope_audit():
    g={(k,r,l):500*k*r*l-99*k-5*l for k,r,l in FLAGS}
    h={(k,r,l):264*(k*r+k*l+r*l)-132*(k+r+l) for k,r,l in FLAGS}
    assert envelope(g)==envelope(h)
    assert third(g)==500 and third(h)==0 and third(envelope(g))==396
    print("old raw, pair raw, common envelope:", third(g), third(h), third(envelope(g)))
    print("identified cells:",list(map(bitstr,record_sets(envelope(g)))))
    # Independent simulation, using the earlier accounting with no extra
    # policy-switch fees. Correctness of all predictions checked per step.
    for m in (1,2,100):
        runs=[]
        for early in (True,False):
            vals=[]
            for d in (0,1):
                s={j:(7*j+j//3)%2 for j in range(1,100)}
                fee=99
                bit=None
                if early:
                    y12=s[1]^s[2]^d
                    bit=s[1]^s[2]^y12
                    fee+=5
                for i,j in TEST_PAIRS[:m]:
                    y=s[i]^s[j]^d
                    if bit is None:
                        fee+=20 if y==0 else 40
                        bit=s[i]^s[j]^y
                        fee+=5
                    else:
                        fee+=25
                        assert s[i]^s[j]^bit==y
                vals.append(fee)
            runs.append(F(sum(vals),2))
        assert runs==[104+25*m,109+25*m]
        print("old protocol",m,"blind, early, delayed:",30*m,*runs)
    # Observationally identical envelopes even for negative raw triple.
    q=dict(h)
    q[(1,0,0)]-=50
    assert envelope(q)==envelope(g) and third(q)==-50

def measure(z,all_paths):
    k,r,l=z
    start,frozen,online=all_paths[z]
    base=all_paths[0,0,0][1]
    bare=all_paths[0,r,0][1]
    warm=all_paths[k,r,0][1]
    K,R,L,U=bare-warm,base-bare,warm-frozen,frozen-online
    assert start+online==start+base-K-R-L-U
    return K,R,L,U,start,start+online

def rows():
    for name,fn in zip(NAMES,SUITE):
        all_paths={z:fn(z) for z in FLAGS}
        scores={z:measure(z,all_paths) for z in FLAGS}
        j={z:v[-1] for z,v in scores.items()}
        best=min(j.values())
        raw={z:j[0,0,0]-j[z] for z in FLAGS}
        v=envelope(raw)
        winners=','.join(bitstr(z) for z in FLAGS if j[z]==best)
        print(name, "best", winners, best, "third raw",third(raw),"optional",third(v))
        for z in FLAGS:
            K,R,L,U,B,J=scores[z]
            I=round(float(100*best/J),4)
            if z in TYPES:
                print(TYPES[z], K,R,L,U,B,J,I)
            yield [name,TYPES.get(z,"Control"),bitstr(z),K,R,L,U,B,*all_paths[z][1:],
                   J,best,winners,I,raw[z],v[z],third(raw),third(v)]

def audit_ties():
    # All 4,005 two-problem workloads, no replacement within each.
    singles={q:{z:peano(z,(q,)) for z in FLAGS} for q in PA_GRID}
    matches=Counter(); ties=[]; failed=[]
    for a,b in combinations(PA_GRID,2):
        f={z:(singles[a][z][0],singles[a][z][1]+singles[b][z][1],
              singles[a][z][2]+singles[b][z][2]) for z in FLAGS}
        out={z:measure(z,f) for z in TYPES}
        if len({c[-1] for c in out.values()})==1: ties.append((a,b,out))
        for x,y in combinations(TYPES,2):
            if out[x][-1]==out[y][-1]:
                matches[TYPES[x],TYPES[y]]+=1
                if out[x][:3]==out[y][:3]: failed.append((a,b,x,y))
    print("equal pair totals",sum(matches.values()),dict(matches),"same profiles",len(failed))
    print("four-way ties:",[(a,b,q[1,0,0][-1]) for a,b,q in ties])
    assert [(a,b) for a,b,_ in ties]==[PA_TIE]
    assert sum(matches.values())==442
    assert not failed

# The classifier below only sees a function from a fresh training decision
# and a test item to online event count. No startup bill or switch is exposed.
def blind_probe(timer):
    K=timer(False,1,1)-timer(False,2,1)
    R=timer(False,9,10)-timer(False,9,9)
    L=timer(False,3,5)-timer(True,3,5)
    return (K,R,L), (int(K>0),int(R==2),int(L>0))

def blind_audit():
    for z in FLAGS:
        def timer(train,a,b):
            k,r,l=z
            _,book=pa_header((k,r,l and train))
            return multiply(a,b,book,r)
        triple,pred=blind_probe(timer)
        assert z==pred
        print("probe",bitstr(z),triple,"inferred",bitstr(pred))

def drift_check():
    for z in TYPES:
        _,_,log=binary_run(z,(41,81),0,0,True,True)
        errors=[t for t,phase,e,c,state in log if e]
        if z[2]: assert errors==[41,81]
        elif z[0] or z[1]: assert errors==list(range(41,81))
        print("switches",bitstr(z),"errors:",len(errors),"first",errors[:3])

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--out",help="optional cost table as a UTF-8 CSV")
    args=parser.parse_args()
    envelope_audit()
    data=list(rows())
    assert len(data)==48
    audit_ties()
    blind_audit()
    drift_check()
    # Formula on unseen progressions, including negative steps.
    expr=discover()[0]
    # Counterfactual: shift the first term to a+d. Fitting must change,
    # the compiler must handle it, the original verifier must reject it.
    perturbed,_=fit([[ap_gold(n,a+d,d) for n in range(5)]
                     for a,d in [(1,0),(0,1)]])
    assert not check_recurrence(perturbed)
    other=compile_fit(perturbed)
    assert expr!=other
    for n in range(1,100):
        for a,d in product((-3,0,2),(-2,0,4)):
            assert execute(expr,n,a,d)==ap_gold(n,a,d)
            assert execute(other,n,a,d)==ap_gold(n,a+d,d)
            assert fast_series(n,a,d)[0]==ap_gold(n,a,d)
    if args.out:
        with open(args.out,"w",encoding="utf-8",newline="") as f:
            writer=csv.writer(f,lineterminator="\n")
            writer.writerow("task agent flags K R L U B frozen online J J_min optimizers I_pct G V D3_G D3_V".split())
            # Keep bit strings unambiguous even in automatic numeric conversion.
            for row in data:
                row[2]="b"+row[2]
                row[12]="b"+row[12].replace(",",",b")
                writer.writerow(row)
    print("PASS")

if __name__=="__main__":
    main()

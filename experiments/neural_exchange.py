#!/usr/bin/env python3
"""Policy transfer check with independently adapted 5-8-1 regressors.

Install NumPy for this experiment only. All predictions use new synthetic
data and a fixed per-size calibration. Timings and model initialization are
not part of the scalar FLOP meter. Read the companion note for scope.
"""
import argparse
import itertools
from statistics import mean, stdev
from math import prod, sqrt
import numpy as np
from paid_grammar import LETTERS, S, emit, hit, plan, sample, terms

D,H=5,8
CAP=32
GOAL=.045
N_CAL=512
N_REP=12
HORIZON=65536
PRICES=(1.,.75,.50,.25)
INIT=np.random.default_rng(410)
W0=INIT.normal(size=(D,H))*.4
V0=INIT.normal(size=(H,1))*.2


def data(seed,n):
    g=np.random.default_rng(seed)
    x=g.normal(size=(n+1,D))
    x[:,-1]=1
    coef=g.normal(size=(D,1))*.4
    y=x@coef+.4*np.maximum(x[:,0:1]-x[:,1:2],0.)
    return x[:-1], y[:-1], x[-1:], float(y[-1,0])


def fit(seed,n):
    """Train both layers from shared starting weights. Test row never trains."""
    x,y,q,target=data(seed,n)
    W,V=W0.copy(),V0.copy()
    train=0
    lr=.11
    scale=2./n
    for step in range(CAP):
        a=np.maximum(x@W,0.)
        e=a@V-y
        mse=float((e.T@e)[0,0]/n)
        train+=2*n*(D*H+H)+n+2*n+1
        if mse<=GOAL:
            break
        dv=a.T@e
        dw=x.T@((e@V.T)*(a>0))
        V-=lr*scale*dv
        W-=lr*scale*dw
        train+=2*n*(2*H+D*H)+n*H+2*(H+D*H)+2
    score=float((np.maximum(q@W,0.)@V)[0,0])
    forward=2*(D*H+H)
    assert np.isfinite(score)
    return train,forward,score,target


def calibrate():
    # Alphabet-independent, disjoint calibration jobs for each support size.
    return {n:mean(sum(fit((934,n,i),n)[:2]) for i in range(N_CAL))
            for n in (16,96)}


def short_words():
    for length in range(4):
        for digits in itertools.product(range(3),repeat=length):
            yield S*prod(LETTERS[j] for j in digits)


def forecast(m,lam,cal,shift):
    x,y=terms(m,lam,1,1)
    pd,qd=terms(m,lam,2,2)
    short=[hit(p,m) for p in short_words()]
    h=sum(t>lam for t in short)
    c=sum(t for t in short if t<=lam)
    rate=cal[96] if shift else cal[16]
    early=2*(h*cal[16]+(x-h)*rate)+pd
    post=2*(c*cal[16]+(y-c)*rate)+qd
    return early,post


def keyseed(rep,side,w):
    return (84012,rep,side,len(w),*map(ord,w))


def run_policy(pairs,pre,rep,shift):
    # Requests reduced to first-use order, with exact frequency weights for RMSE.
    # Hits add no floating-point work. No information is passed to setup.
    store={}
    ans={}
    ntrain=forward=0
    def acquire(k):
        nonlocal ntrain,forward
        if k not in store:
            side,w=k
            n=96 if shift and len(w)>3 else 16
            t,p,z,y=fit(keyseed(rep,side,w),n)
            ntrain+=t
            forward+=p
            store[k]=z,y
        return store[k]
    def combine(x):
        nonlocal forward
        a,b=acquire((0,x[0])),acquire((1,x[1]))
        ans[x]=(a[0]+b[0],a[1]+b[1])
        forward+=1
    for k in pre[0]:
        acquire(k)
    for x in pre[1]:
        combine(x)
    setup=(ntrain,forward)
    ntrain=forward=0
    for x in pairs:
        if x not in ans:
            combine(x)
    scores=[ans[x][0] for x in pairs]
    error=sum(pairs[x]*(ans[x][0]-ans[x][1])**2 for x in pairs)
    return (*setup,ntrain,forward,error, scores)


def study():
    from collections import Counter
    cal=calibrate()
    print('Calibrated FLOPs',cal)
    plans=[plan(HORIZON,p) for p in PRICES]
    predictions={(j,p):forecast(HORIZON,p,cal,j) for j in (False,True) for p in PRICES}
    results=[]
    for shift in (False,True):
        batches=[[] for p in PRICES]
        for rep in range(N_REP):
            pairs=Counter(sample(HORIZON,107103+rep))
            ref=None
            for pre,logs in zip(plans,batches):
                *stats,scores=run_policy(pairs,pre,rep,shift)
                if ref is None:
                    ref=scores
                assert scores==ref
                logs.append(stats)
        for p,logs in zip(PRICES,batches):
            tr,fwd,adapt,score,err=map(mean,zip(*logs))
            post=[r[2]+r[3] for r in logs]
            saving=[a[2]+a[3]-x for a,x in zip(batches[0],post)]
            prep=[r[0]+r[1] for r in logs]
            ratio=mean(saving)/mean(prep) if mean(prep) else None
            paired_se=(stdev(s-ratio*b for s,b in zip(saving,prep)) /
                       (sqrt(N_REP)*mean(prep))) if ratio is not None else ''
            early,late=predictions[shift,p]
            results.append(dict(condition='length' if shift else 'fixed',
                m=HORIZON,reps=N_REP,price=p,cal16=cal[16],cal96=cal[96],
                prep_fit=tr,prep_score=fwd,online_fit=adapt,online_score=score,
                online_se=stdev(post)/sqrt(N_REP),rmse=sqrt(err/HORIZON),
                flat_pred=predictions[False,p][1],pred_early=early,pred_online=late,
                predicted_exchange=(predictions[shift,1.][1]-late)/early if early else '',
                observed_exchange=ratio if ratio is not None else '',
                paired_se=paired_se))
    return results


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled.')
    p=argparse.ArgumentParser()
    p.add_argument('--out',required=True)
    args=p.parse_args()
    rows=study()
    emit(rows,args.out)
    print('PASS  equal predictions for all four schedules in each condition')

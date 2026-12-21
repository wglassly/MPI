#!/usr/bin/env python3
"""Paired transfer to unseen compositions. Requires NumPy, no network access.

Train three shared matrices on short words. Evaluate fixed checkpoints on
the same unseen long words with local adaptation and an exact verifier.
A within-length shuffle preserves the multiset of short answers.
"""
import argparse
from collections import defaultdict
from itertools import product
from math import sqrt
from statistics import mean, stdev

import numpy as np
from paid_grammar import emit

D, A, SUPPORT = 5, 3, 8
CHECKPOINTS = (0, 8, 32, 128)
N_SEEDS, N_TEST = 24, 512
MM = 2*D**3


def forward(weights, w):
    states = [weights[w[0]]]
    for i in w[1:]:
        states.append(weights[i] @ states[-1])
    return states


def update(weights, labels, words):
    """Full batch derivative of mean half squared Frobenius error."""
    g = np.zeros_like(weights)
    bill = 0
    for w, y in zip(words, labels):
        states = forward(weights, w)
        delta = states[-1] - y
        bill += (len(w)-1)*MM + D*D
        for t in range(len(w)-1, 0, -1):
            g[w[t]] += delta @ states[t-1].T
            delta = weights[w[t]].T @ delta
            bill += 2*MM + D*D
        g[w[0]] += delta
        bill += D*D
    weights -= (0.24/len(words))*g
    return bill + 2*A*D*D


def evaluate(weights, tasks):
    # Each long word starts from the same frozen matrices. No local update
    # changes another word's prediction or a subsequent checkpoint.
    good = steps = requests = bill = 0
    for w, answer, x, y in tasks:
        m = forward(weights, w)[-1].copy()
        bill += (len(w)-1)*MM
        # The verifier exposes one equality bit. After a miss, the solver
        # gets eight labeled mixtures. The target permutation stays private.
        for j in range(65):
            requests += 1
            if np.array_equal(m.argmax(axis=0), answer):
                good += int(j == 0)
                break
            if j == 64:
                raise AssertionError("unverified answer")
            error = m @ x - y
            m -= 0.25*(error @ x.T)
            bill += 4*D*D*SUPPORT + D*SUPPORT + 2*D*D
            steps += 1
        assert np.isfinite(m).all()
    assert requests == len(tasks)+steps
    return dict(first=good/len(tasks), steps=steps, support=SUPPORT*(len(tasks)-good),
                checks=requests, online=bill)


def panel(seed, lengths):
    words = [w for n in lengths for w in product(range(A), repeat=n)]
    g = np.random.default_rng(72001+seed)
    teacher = np.array([np.eye(D)[g.permutation(D)] for _ in range(A)])
    init = np.broadcast_to(np.eye(D), (A,D,D)).copy()
    init += 0.04*g.normal(size=init.shape)
    short = np.stack([forward(teacher, w)[-1] for w in words])
    shuffled = short.copy()
    for n in lengths:
        ix = [i for i,w in enumerate(words) if len(w)==n]
        shuffled[ix] = short[g.permutation(ix)]
    # Generate test words and data once. No test metric selects a checkpoint.
    tasks, seen = [], set(words)
    while len(tasks) < N_TEST:
        w = tuple(g.integers(A, size=int(g.integers(7,10))).tolist())
        if w in seen:
            continue
        seen.add(w)
        true = forward(teacher, w)[-1]
        x = np.linalg.qr(g.normal(size=(SUPPORT,D)))[0].T
        assert np.allclose(x @ x.T, np.eye(D))
        tasks.append((w, true.argmax(axis=0), x, true @ x))

    cold = evaluate(init, tasks)
    # This control deliberately uses the same dense forward path. A
    # direct zero predictor without the forward pass is cheaper still.
    zero = evaluate(np.zeros_like(init), tasks)
    assert zero['steps'] == len(tasks) and zero['first'] == 0
    gain0 = cold['online'] - zero['online']
    yield 'zero', 0, dict(prep=0, **zero, total=zero['online'], saved=gain0, net=gain0)
    for label, targets in [('aligned',short), ('shuffled',shuffled)]:
        weights = init.copy()
        paid = 0
        for epoch in range(CHECKPOINTS[-1]+1):
            if epoch in CHECKPOINTS:
                r = evaluate(weights, tasks)
                if not epoch:
                    assert r == cold
                gain = cold['online']-r['online']
                yield label, epoch, dict(prep=paid, **r, total=paid+r['online'],
                                         saved=gain, net=gain-paid)
            if epoch < CHECKPOINTS[-1]:
                paid += update(weights, targets, words)


def study(lengths):
    batches = defaultdict(list)
    for seed in range(N_SEEDS):
        for label, epoch, r in panel(seed, lengths):
            batches[label,epoch].append(r)
    rows = []
    for (label,epoch), trials in batches.items():
        means = {k:mean(t[k] for t in trials) for k in trials[0]}
        def se(arr):
            return stdev(arr)/sqrt(N_SEEDS)
        difference = [x['saved']-y['saved'] for x,y in zip(
            batches['aligned',epoch], batches['shuffled',epoch])]
        rows.append(dict(labels=label, updates=epoch, seeds=N_SEEDS,
                         train_words=sum(A**n for n in lengths), test_words=N_TEST, **means,
                         exchange=means['saved']/means['prep'] if epoch else '',
                         saved_se=se([x['saved'] for x in trials]),
                         paired_advantage=mean(difference) if label=='aligned' else '',
                         paired_se=se(difference) if label=='aligned' else ''))
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', required=True)
    args = parser.parse_args()
    emit(study((1,2,3)) + study((2,3)), args.out)

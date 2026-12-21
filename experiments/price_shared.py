#!/usr/bin/env python3
"""Reprice the frozen, paired shared-word experiment. Standard library only."""
import argparse
import csv
from fractions import Fraction as F
from math import log10
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Each short target was one complete 5 by 5 matrix. 5 means indexing
# its price by five columns, not treating this as an information identity.
REF = dict(online=512*890, support=512*8, checks=512*2)


def ledger(path):
    with path.open(encoding="utf8") as f:
        raw = list(csv.DictReader(f))
    assert len(raw) == 18
    data = {}
    for row in raw:
        key = int(row['train_words']),row['labels'],int(row['updates'])
        assert key not in data and int(row['test_words']) == 512
        # Undo six-place rounding of means of integer counters over 24 seeds.
        n = int(row['seeds'])
        counts = {}
        for column in ('prep','online','steps','support','checks'):
            x = F(row[column])
            counts[column] = F(round(x*n), n)
            assert abs(counts[column]-x) <= F(1,2_000_000)
        assert counts['steps'] + 512 == counts['checks']
        assert counts['online']-890*counts['steps'] >= 0
        data[key] = counts
    for n in (36,39):
        zero = data[n,'zero',0]
        assert zero['checks']==REF['checks'] and zero['support']==REF['support']
        assert len({r['online']-890*r['steps'] for k,r in data.items() if k[0]==n})==1
    return data


def boundary(record,n,h,g=0,verify=0):
    # h=0 is a sentinel for infinite reuse. g is rows per training matrix.
    per = F(1,h) if h else F(0)
    avoided = REF['support']-record['support']-per*n*g
    extra = record['online']-REF['online']+per*record['prep']
    extra += verify*(record['checks']-REF['checks'])
    if avoided <= 0:
        raise ValueError('Boundary needs positive net row savings')
    return extra/avoided


def bill(r,n,h,p,g,v):
    return r['prep']+n*g*p+h*(r['online']+p*r['support']+v*r['checks'])


def tables(data):
    for n in (36,39):
        r=data[n,'aligned',128]
        uc = r['prep']/(data[n,'aligned',0]['online']-r['online'])
        uz = r['prep']/(data[n,'zero',0]['online']-r['online'])
        for h in (1,2,5,10,20,50,100,0):
            for g in (0,5):
                for v in (0,100):
                    p=boundary(r,n,h,g,v)
                    if h:
                        baseline = h*(REF['online']+p*REF['support']+v*REF['checks'])
                        assert bill(r,n,h,p,g,v)==baseline
                        for change in (-1,1):
                            rival = h*(REF['online']+(p+change)*REF['support']+v*REF['checks'])
                            assert (rival-bill(r,n,h,p+change,g,v))*change > 0
                    yield dict(train_words=n,streams=h or 'infinite',rows_per_matrix=g,
                               price_per_check=v,price_per_support_row=f'{float(p):.6f}',
                               cold_break_even_streams=f'{float(uc):.6f}',
                               dense_zero_break_even_streams=f'{float(uz):.6f}')


def figure(data):
    # Logarithmic axes. Each side uses the same absolute scales.
    svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="625" viewBox="0 0 1160 625">',
         '<title>Which strategy has the smaller bill?</title>',
         '<desc>Above each solid boundary the 128-update shared model costs less than direct fallback. Dashed boundaries omit the price of training data.</desc>',
         '<rect width="1160" height="625" fill="#fff"/>',
         '<g font-family="DejaVu Sans,Arial,sans-serif" fill="#173247">']
    def label(x,y,t,size=15,weight=400,align='start',color='#173247'):
        svg.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" font-weight="{weight}" text-anchor="{align}" fill="{color}">{t}</text>')
    def line(a,b,c,d,color='#cbdadf',w=1,dash=''):
        svg.append(f'<path d="M{a:.2f} {b:.2f} L{c:.2f} {d:.2f}" stroke="{color}" stroke-width="{w}" {dash}/>')
    label(48,43,'The price of a fallback label changes the winner',27,700)
    label(48,75,'128 shared updates vs direct zero fallback  /  512 unseen words per stream  /  equal exact delivery',16)
    for x0,n in ((98,36),(652,39)):
        r=data[n,'aligned',128]
        label(x0,123,'No singleton labels' if n==36 else 'Including singleton labels',20,700)
        label(x0,146,f'{n} training matrices  ·  FLOP equivalents per support row',13)
        X=lambda h:x0+214*log10(h)
        Y=lambda p:177+302*(log10(3200)-log10(p))/(log10(3200)-log10(75))
        def curve(g):
            # Pass exact rational stream counts into the extrapolation.
            return [(X(float(h)),Y(float(boundary(r,n,h,g)))) for h in
                    [F(round(10**(i/90)*100000),100000) for i in range(181)]]
        def points(ps):
            return ' '.join(f'{x:.2f},{y:.2f}' for x,y in ps)
        a=curve(5)
        svg.append(f'<rect x="{x0}" y="177" width="428" height="302" fill="#fff0df"/>')
        svg.append(f'<polygon points="{points([(x0,177), (x0+428,177)]+a[::-1])}" fill="#dcf4ef"/>')
        for p in (100,200,500,1000,2000):
            line(x0,Y(p),x0+428,Y(p))
            label(x0-10,Y(p)+5,f'{p:,}',13,400,'end')
        for h in (1,2,5,10,20,50,100):
            line(X(h),177,X(h),479)
            label(X(h),501,str(h),14,400,'middle')
        for g,col,w,dash in [(0,'#7c5645',2.4,'stroke-dasharray="6 4"'),(5,'#00685e',3.4,'')]:
            svg.append(f'<polyline fill="none" stroke="{col}" stroke-width="{w}" {dash} points="{points(curve(g))}"/>')
        for h in (1,10,100):
            p=float(boundary(r,n,h,5))
            svg.append(f'<circle cx="{X(h):.2f}" cy="{Y(p):.2f}" r="4.8" fill="#00685e"/>')
            label(X(h)+(-5 if h==100 else 9),Y(p)-11,f'{p:,.1f}',14,700,'end' if h==100 else 'start','#005e55')
        label(x0+238,237,'Shared model wins',16,700,'middle','#005e55')
        label(x0+83,422,'Fallback wins',16,700,'middle','#874423')
        label(x0+214,528,'Streams per trained model',15,600,'middle')
    line(52,560,96,560,'#00685e',3.4)
    label(110,565,'Training matrix priced at five rows',15)
    line(495,560,539,560,'#7c5645',2.4,'stroke-dasharray="6 4"')
    label(551,565,'Training labels free',15)
    label(48,601,'Both lines charge training FLOPs. Verification is free in this slice. Curves project the 24-seed mean with no cross-stream cache.',14)
    return '\n'.join(svg+['</g></svg>'])+'\n'


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--svg', type=Path, required=True)
    args=p.parse_args()
    data=ledger(ROOT/'results/shared_words.csv')
    rows=list(tables(data))
    with args.out.open('w',newline='',encoding='utf8') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    args.svg.write_text(figure(data),encoding='utf8')


if __name__=='__main__':
    main()

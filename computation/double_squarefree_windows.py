"""Finish the four finite second-prime intervals.

Feed the complete output of double_squarefree_seconds.cpp over the indicated
large interval. Smaller second-prime exceptions are already listed by stage 1.
If r has one old-block replacement Q=1+c(r-1), and p,r>5387, multiplying
the replacement by p works. Indeed choose h in the removed block. Then
c/k <= (h-1)/h and c>=h-1, and p-h > p/(r-1) as r>p>=h+2.
Thus the witness ratio is at most (n/a)*(h-1)/h*(1+1/(c(r-1)))*p/(p-1)
and this is less than n/a. Also Q>r>p, ensuring coprimality.
"""
import argparse
from collections import Counter
import json
from double_squarefree_refine import *


def solve_targets(keepers, windows):
    stats=Counter()
    winners=[]
    exact_rows=[]
    for r in keepers:
        untested=[p for p,end in windows if p<r<=end]
        if not untested:
            continue
        if next(robust_direct(r,min(untested),stop=1,strict=True),None) is not None:
            stats['reverse']+=1
            continue
        stats['no_reverse']+=1
        rf=factor_small(r-1)
        for p in untested:
            try:
                tag=settle(p,r,rf,exact_rows)
            except ArithmeticError as exc:
                if not str(exc).startswith('NEW '):
                    raise
                tf=merged(target_factors(p),rf)
                D=BASE_A*(p-1)*(r-1)
                m=least_preimage(tf)
                require(m*V>D*U and m<=BASE_N*p*r,'new comparison mismatch')
                rows=factor_witness(m,D,tf)
                wins=dict(p=p,r=r,a=D,m=m,minimum_factorization=rows)
                print('strict improvement',wins,flush=True)
                winners.append(wins)
                tag='new'
            stats[tag+'_pairs']+=1
    return dict(stats=stats, winners=winners, exact=exact_rows)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--source',default='double_squarefree_seconds.txt')
    parser.add_argument('--output',default='double_squarefree_windows.json')
    args=parser.parse_args()
    stage=json.loads((HERE/'double_squarefree_stage1.json').read_text())
    windows=json.loads((HERE/'double_squarefree_refined.json').read_text())['windows']
    small=[p for p,qs in stage['special'] if not qs]
    extra=list(map(int,(HERE/args.source).read_text().split()))
    require(extra==sorted(set(extra)) and all(stage['limit']<r<=max(q for p,q in windows) for r in extra),'invalid second-prime file')
    res=solve_targets(small+extra,windows)
    res['small_zero']=len(small)
    res['native_left']=len(extra)
    print(res['stats'], 'strict improvements', len(res['winners']), flush=True)
    (HERE/args.output).write_text(json.dumps(res,indent=1)+'\n')


if __name__=='__main__':
    main()

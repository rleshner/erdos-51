"""Refine the exceptional first primes in double_squarefree_stage1.json."""
import json
from math import gcd,prod
from double_squarefree_search import *


def factor_witness(m,D,fac):
    remaining=m
    factors=[]
    for d in divisors(fac):
        q=d+1
        if remaining%q or not successor_is_prime(d,fac):
            continue
        e=0
        while remaining%q==0:
            remaining//=q
            e+=1
        factors.append((q,e))
    require(remaining==1 and prod((q-1)*q**(e-1) for q,e in factors)==D,
            'wrong witness factorization')
    return factors


def merged(a,b):
    out=a.copy()
    for p,e in b.items():
        out[p]=out.get(p,0)+e
    return out


def settle(p,r,rf,exact_rows=None):
    require(p<r and prod(t**e for t,e in rf.items())==r-1, 'invalid pair')
    pf=factor_small(p-1)
    if any(q!=p for q in robust_direct(r,p,tuple(rf),1,strict=True)):
        return 'reverse'
    # A first Q=p in the reverse pass is impossible (Q>r); this assertion
    # makes the coprimality transparent even if a small first prime occurs.
    total=BASE_A*(p-1)*(r-1)
    for k,c,cbasis in [(1,1,()),*BLOCKS]:
        d=c*(p-1)*(r-1)
        q=1+d
        co=BASE_N//k
        if co*q*V >= total*U or co%q==0:
            continue
        if prime_d(d,(*cbasis,*pf,*rf)):
            return 'both'
    tf=merged(merged(BASE_A_FACTORS,pf),rf)
    for d in divisors(tf):
        h=total//d
        if d>h or d in (1,h) or h%2 or d%2:
            continue
        if prime_d(d,tf) and prime_d(h,tf):
            m=(d+1)*(h+1)
            if m*V<total*U:
                return 'two_primes'
    m=least_preimage(tf)
    if exact_rows is not None:
        exact_rows.append(dict(p=p, r=r, a=total, m=m))
    require(m*V!=total*U, f'unaccounted equality at {p=} {r=}')
    require(m*V<total*U, f'NEW {p=} {r=} {total=} {m=}')
    return 'exact'


def refine():
    stage=json.loads((HERE/'double_squarefree_stage1.json').read_text())
    windows=[]
    equality_endpoints=[]
    counts={}
    zero_results=[]
    def resolve(p,r,rf):
        tag=settle(p,r,rf)
        counts[tag]=counts.get(tag,0)+1
    for p,qs in stage['special']:
        if qs:
            r=qs[0]
            if r>p and r not in OLD:
                c=(r-1)//(p-1)
                require(c*(p-1)==r-1 and c in {b[1] for b in BLOCKS},'incorrect collision')
                resolve(p,r,merged(factor_small(c),factor_small(p-1)))
            continue
        tf=target_factors(p)
        D=BASE_A*(p-1)
        m=least_preimage(tf)
        factors=factor_witness(m,D,tf)
        diff=U*D-m*V
        require(diff>0,'uncapped minimum')
        endpoint, remainder=divmod(U*D,diff)
        if not remainder and endpoint>p:
            equality_endpoints.append([p,endpoint])
        cap=(U*D-1)//diff
        if cap>p:
            windows.append((p,cap))
            print('finite interval',p,cap,flush=True)
        collisions=[]
        for r,e in factors:
            if r>max(p,cap) and r not in OLD:
                # r divides a preimage, hence r-1 divides its totient D.
                rf={t:0 for t in tf}
                left=r-1
                for t in tf:
                    while left%t==0:
                        rf[t]+=1
                        left//=t
                require(left==1,'unfactored collision predecessor')
                resolve(p,r,{t:e for t,e in rf.items() if e})
                collisions.append(r)
        zero_results.append(dict(p=p,m=m,cap=cap,collisions=collisions))
    require(equality_endpoints==[[12_658_967,687_830_867]],'unexpected equality endpoint')
    results=dict(windows=windows,checks=counts,zeros=zero_results,
                 equality_endpoints=equality_endpoints)
    (HERE/'double_squarefree_refined.json').write_text(json.dumps(results,indent=1)+'\n')
    print('finite intervals',windows,'explicit pairs',counts,flush=True)


if __name__=='__main__':
    refine()

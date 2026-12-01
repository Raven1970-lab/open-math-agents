"""Portable, standard-library-only independent verifier for the beyond24 snapshot.
Run: python verify_trace.py --self-test
Run: python verify_trace.py --i 25 [--directory /path/to/beyond24]
At an actual exponent this may take substantial time; memory usage is independent of the exponent.
"""
import argparse,json
from pathlib import Path
from math import factorial,comb,gcd,lcm
from functools import lru_cache

def prime_factors(n):
 p=2;res=[]
 while p*p<=n:
  if n%p==0:
   res.append(p)
   while n%p==0:n//=p
  p+=1
 if n>1:res.append(n)
 return res

def ord2(m,k):
 n=m;L=1
 for p in range(3,k+1,2):
  if n%p:continue
  pp=1
  while n%p==0:n//=p;pp*=p
  # At this point any composite p has already had a prime divisor removed.
  l=(pp//p)*(p-1)
  for q in prime_factors(l):
   while l%q==0 and pow(2,l//q,pp)==1:l//=q
  L=lcm(L,l)
 assert n==1 and pow(2,L,m)==1%m
 return L

def signed_words(k,w):
 # Coefficients in descending rather than increasing polynomial order.
 c=[1]
 for j in range(k):
  n=[0]*(len(c)+1)
  for t,q in enumerate(c):n[t]+=q;n[t+1]-=j*q
  c=n
 out=[];carry=0
 for q in reversed(c):
  carry,z=divmod(q+carry,2**w);assert carry in (-1,0);out.append((-carry,z))
 assert carry==0
 return out[::-1]

def long_msb(d,r,n,b):
 p=0
 while n:
  t=min(n,32768)
  q,r=divmod((r << t)+((1 << t)-1 if b else 0),d);p^=q.bit_count()%2;n-=t
 return p,r

def calculate(k,a,w=192):
 d=factorial(k);d//=d&-d
 E=a-w;r=0;mask=0;ells=[];rs=[];seg=[]
 for j,(b,z) in enumerate(signed_words(k,w)):
  L=ord2(d//gcd(d,r+b),k);ells.append(L)
  top=((r+b)*pow(2,E,d)-b)%d
  n=E%(2*L)
  if n<=L:start,end=r,top
  else:start,end,n=top,r,2*L-n
  ps=0;s=0;sm=0
  while n:
   q=min(250000000,n);pr,start=long_msb(d,start,q,b)
   sm|=pr<<s;ps^=pr;s+=1;n-=q
  assert start==end;seg.append(sm)
  q,r=divmod((top<<w)+z,d);rs.append(r)
  mask|=(ps^(q.bit_count()%2))<<j
 assert not r
 return dict(mask=mask,ell=ells,r=rs,seg=seg,parity=mask.bit_count()%2)
if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--self-test',action='store_true')
 parser.add_argument('--i',type=int);parser.add_argument('--directory',type=Path,default=Path(__file__).resolve().parent)
 args=parser.parse_args()
 if args.self_test:
  for k in range(25,41):
   for a in (192,193,305,647):
    assert calculate(k,a)['parity']==comb(1<<a,k).bit_count()%2
  print('64 full-integer comparisons passed')
 if args.i is not None:
  target=json.loads((args.directory/'witnesses.json').read_bytes())[str(args.i)]
  actual=calculate(target['k'],target['a'])
  assert actual['parity']==0 and all(actual[k]==target[k] for k in ('mask','ell','r','seg'))
  print('Independent MSB trace verified for i=',args.i)
 if not args.self_test and args.i is None:parser.print_help()

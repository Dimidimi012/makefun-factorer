import os,sys
from math import gcd,isqrt,prod
S=[p for p in range(2,1000)if all(p%q for q in range(2,isqrt(p)+1))]
P=prod(S)
def prime(n):
 d,s=n-1,0
 while d%2<1:d//=2;s+=1
 for a in S[:12]:
  x=pow(a,d,n)
  if x in(1,n-1):continue
  for _ in range(s-1):
   x=x*x%n
   if x==n-1:break
  else:return 0
 return 1
def rho(n):
 for c in range(1,64):
  y,r,g=c+1,1,1
  while g<2 and r<262144:
   x=y
   for _ in range(r):y=(y*y+c)%n
   k=0
   while k<r and g<2:
    z,q=y,1
    for _ in range(min(128,r-k)):y=(y*y+c)%n;q=q*(x-y)%n
    g=gcd(q,n);k+=128
   r*=2
  if g==n:
   g=1
   while g<2:z=(z*z+c)%n;g=gcd(x-z,n)
  if 1<g<n:return g
def factor(n,o):
 if n<2:return
 r=isqrt(n)
 if r*r==n:factor(r,o);factor(r,o);return
 if prime(n):o[n]=o.get(n,0)+1;return
 d=rho(n);factor(d,o);factor(n//d,o)
def sigma(n):
 o={};g=gcd(n,P)
 for p in S:
  if g<2:break
  if g%p<1:
   g//=p;e=0
   while n%p<1:n//=p;e+=1
   o[p]=e
 factor(n,o);t=1
 for p,e in o.items():t*=(p**(e+1)-1)//(p-1)
 return t
try:f=[x for x in os.listdir('/input')if'.in'in x][0]
except:f=''
d=open('/input/'+f,'rb').read().split()if f else sys.stdin.buffer.read().split()
c={};o=[]
for t in d[1:1+int(d[0])]:
 n=int(t)
 if n not in c:c[n]=str(sigma(n))
 o.append(c[n])
t='\n'.join(o)+'\n'
if f:os.makedirs('/output',exist_ok=1);open('/output/'+f[:-3]+'.out','w').write(t)
else:sys.stdout.write(t)

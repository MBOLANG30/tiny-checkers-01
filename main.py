import json,os,urllib.request as u
R=((0,1),(2,3),(0,1,2,3));S=[];N=[];P=[];Q=[]
for q in range(32):
 r=q//4;f=q%4*2+r%2;N.append(chr(97+f)+str(r+1));s=[]
 for dr,df in((1,-1),(1,1),(-1,-1),(-1,1)):
  a=r+dr;b=f+df;s.append(a*4+b//2 if(a|b)>>3==0 else-1)
 S.append(s);v=[0,0,2,4,7,11,16,0][r]+(3 if 1<r<6 and 1<f<6 else 0)-(f%7==0)
 if r==0:v+=8 if f in(2,6)else 4 if f==4 else 0
 P.append(v);Q.append(3*(min(f,7-f)+min(r,7-r))-6)
def E(b,w,k,sd):
 s=m=n=0;x=b
 while x:
  q=x.bit_length()-1;x^=1<<q;n+=1;g=(k>>q)&1
  if g:s+=175+Q[q];m+=175
  else:s+=100+P[q];m+=100
 x=w
 while x:
  q=x.bit_length()-1;x^=1<<q;n+=1;g=(k>>q)&1;z=31-q
  if g:s-=175+Q[q];m+=175
  else:s-=100+P[z];m+=100
 t=m*(24-n)//96;v=s+t*((s>0)-(s<0))
 return v*(1,-1)[sd]
def AP(b,w,k,sd,f,t,c):
 g=(k>>f)&1
 if sd:w^=1<<f|1<<t;b&=~c
 else:b^=1<<f|1<<t;w&=~c
 k&=~((1<<f)|c)
 if g or(t>27 if sd<1 else t<4):k|=1<<t
 return b,w,k
def CG(b,w,k,sd,s,cm,f,o):
 for i in R[2 if(k>>s)&1 else sd]:
  m=S[s][i]
  if m<0 or not((w if sd<1 else b)>>m)&1:continue
  t=S[m][i]
  if t<0 or((b|w)>>t)&1:continue
  B,W,K=AP(b,w,k,sd,s,t,1<<m);c=cm|(1<<m)
  if(K>>t)&1 and not(k>>s)&1:o.append(f|t<<5|c<<10)
  else:
   q=len(o);CG(B,W,K,sd,t,c,f,o)
   if len(o)==q:o.append(f|t<<5|c<<10)
def GN(b,w,k,sd):
 u=b if sd<1 else w;o=[];x=u
 while x:
  q=x.bit_length()-1;x^=1<<q;CG(b,w,k,sd,q,0,q,o)
 if o:return o
 z=b|w;x=u
 while x:
  q=x.bit_length()-1;x^=1<<q
  for i in R[2 if(k>>q)&1 else sd]:
   t=S[q][i]
   if t>=0 and not(z>>t)&1:o.append(q|t<<5)
 return o
def QS(b,w,k,sd,al,be,pl,q):
 global NN;NN+=1
 if NN>=LIM:raise AB
 if q>=40:return 0
 v=E(b,w,k,sd)
 if v>=be:return be
 if v>al:al=v
 o=[];x=b if sd<1 else w
 while x:
  s=x.bit_length()-1;x^=1<<s;CG(b,w,k,sd,s,0,s,o)
 o.sort(key=lambda m:-(m>>10).bit_count())
 for m in o:
  f=m&31;t=(m>>5)&31;c=m>>10;B,W,K=AP(b,w,k,sd,f,t,c);s=-QS(B,W,K,sd^1,-be,-al,pl+1,0)
  if s>al:al=s
  if al>=be:break
 return al
def SR(b,w,k,sd,dp,al,be,pl,q):
 global NN;NN+=1
 if NN>=LIM:raise AB
 if q>=40:return 0
 y=b|(w<<32)|(k<<64)|(sd<<96);e=T.get(y);bm=0
 if e:
  if e[0]>=dp:
   if e[2]==0:return e[1]
   if e[2]==1:al=max(al,e[1])
   elif e[2]==2:be=min(be,e[1])
   if al>=be:return e[1]
  bm=e[3]
 if dp<=0:return QS(b,w,k,sd,al,be,pl,q)
 ms=GN(b,w,k,sd)
 if not ms:return-10**6+pl
 ao=al;ms.sort(key=lambda m:(m!=bm,-(m>>10).bit_count(),-H[sd*1024+(m&1023)]));bs=-I;bn=ms[0]
 for m in ms:
  f=m&31;t=(m>>5)&31;c=m>>10;B,W,K=AP(b,w,k,sd,f,t,c);s=-SR(B,W,K,sd^1,dp-1,-be,-al,pl+1,(q+1)*(c==0))
  if s>bs:bs=s;bn=m
  if s>al:al=s
  if al>=be:
   if c==0:H[sd*1024+(m&1023)]+=dp*dp+1
   break
 T[y]=(dp,bs,1 if bs>=be else 2 if bs<=ao else 0,bn)
 return bs
def RT(b,w,k,sd,q):
 global NN;ms=GN(b,w,k,sd)
 if len(ms)==1:return ms[0]
 NN=0;T.clear();bm=ms[0]
 for d in range(1,13):
  try:
   al=-I;be=I;bs=-I;bn=bm
   for m in sorted(ms,key=lambda m:(m!=bm,-(m>>10).bit_count(),-H[sd*1024+(m&1023)])):
    f=m&31;t=(m>>5)&31;c=m>>10;B,W,K=AP(b,w,k,sd,f,t,c);s=-SR(B,W,K,sd^1,d-1,-be,-al,1,(q+1)*(c==0))
    if s>bs:bs=s;bn=m
    if s>al:al=s
    if al>=be:break
   bm=bn
  except AB:break
 return bm
def PT(b,w,k,sd,f,t,c):
 z=(b|w)&~(1<<f);ds=R[2 if(k>>f)&1 else sd]
 def df(u,rem,ph):
  if u==t and rem==0:return ph
  for i in ds:
   m=S[u][i]
   if m<0 or not(rem>>m)&1:continue
   l=S[m][i]
   if l<0 or((z&~(c^rem))>>l)&1:continue
   r=df(l,rem^(1<<m),ph+[l])
   if r is not None:return r
  return None
 return''.join(N[x] for x in df(f,c,[f]))
def PS(p,o):return json.load(u.urlopen(u.Request(U+p,data=json.dumps(o).encode())))
def MN():
 g=PS('/game',{})
 while 1:
  s=g['status']
  if s[0]=='d':break
  if s[0]=='o':g=PS('/game',{});continue
  a,sd,q=g['position'].split();b=w=k=0
  for i,ch in enumerate(a):
   if ch!='.':
    if ch in'bB':b|=1<<i
    else:w|=1<<i
    if ch<'a':k|=1<<i
  sd=sd=='w';m=RT(b,w,k,sd,int(q));f=m&31;t=(m>>5)&31;c=m>>10
  g=PS('/move',{'game':g['game'],'move':PT(b,w,k,sd,f,t,c) if c else N[f]+N[t]})
U=os.getenv('MAKEFUN_ENV_URL');LIM=15000;T={};H=[0]*2048;NN=0;I=10**7
class AB(Exception):pass
if __name__=='__main__':MN()

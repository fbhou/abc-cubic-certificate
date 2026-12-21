// Degree 12 proof search for the intermediate range.
// This program proposes instructions, cuts and residues. Every transition
// and every price used by a proof is checked in Lean.
// Build and run via rebuild_middle.py. The file grades.inc is generated.
#include <algorithm>
#include <array>
#include <numeric>
#include <map>
#include <set>
#include <vector>
#include <iostream>
#include <cstdint>
#include <climits>
#include <cmath>
#include <cstdlib>
#include <stdexcept>
#include <fstream>
#include <gmpxx.h>
using namespace std;
using I=int64_t;
using Z=mpz_class;
struct Rule{int d,F[40],G[3][3][121];};
#include "grades.inc"

using Mix=array<int,5>;
constexpr int HIGH=215;
constexpr I INF=I(1)<<60;
I fl(I x,I y){if(y<0)return fl(-x,-y);return x>=0? x/y : -1-((-x-1)/y);}
I ce(I x,I y){return -fl(-x,y);}
I scale(I x,I b,I u){return x*(x>=0?b:u);}
I higher(I x,I b,I u){return x*(x>0?u:b);}
int lookup(const Rule& a,int z,int j,int m){return a.G[z][j][min(m,120)];}
vector<int> primes,lg;
int PH,topSector;
constexpr int LARGE=1024;
int powLow(int p){
  Z n;
  mpz_ui_pow_ui(n.get_mpz_t(),p,Ls);
  return int(mpz_sizeinbase(n.get_mpz_t(),2))-1;
}
void begin_search(){
  vector<bool> composite(LARGE);
  for(int p=2;p<LARGE;p++)if(!composite[p]){
    primes.push_back(p);
    lg.push_back(powLow(p));
    for(int i=p*2;i<LARGE;i+=p)composite[i]=true;
  }
}
struct Mark{
  int pi,z,j,l,u;
  I lo()const{return lg[pi];}
  I hi()const{return lg[pi]+(pi>0);}
  int p()const{return primes[pi];}
};
struct Combo{
  Mix mix;
  Rule t;
  int F;
  int W0;
  Combo(Mix m,int left,int right):mix(m),t{}{
    for(int k=0;k<5;k++)if(int w=m[k]){
      auto&a=::data[k];t.d+=w*a.d;
      for(int i=0;i<40;i++)t.F[i]+=w*a.F[i];
      for(int z=0;z<3;z++)for(int j=0;j<3;j++)for(int i=1;i<=120;i++)t.G[z][j][i]+=w*a.G[z][j][i];
    }
    F=*max_element(t.F+left,t.F+right);
    W0=0;for(int j=0;j<3;j++) W0=max(W0,-lookup(t,2,j,1));
  }
};
vector<Combo> rows;
int lower[3],upper[3],lastBand;
// Candidate supporting slopes in the three log-height coordinates.
// The constant correction at 3 may be negative even when 3 is absent.
struct Price{
  int k,w,s[3];
  I irr[2]{},slope,rhs;
  I mmin(int z,int j,int l,int u) const{
    auto&a=rows[k].t;
    I r=INF;
    for(int m=l;m<=min(u,120);m++)
      r=min(r,I(lookup(a,z,j,m))+w-I(s[j])*m);
    if(u>120)r=min(r,I(lookup(a,z,j,120))+w-I(s[j])*(s[j]<0?max(l,120):u));
    return r;
  }
  Price(int index,int r,int W,bool alt):k(index),w(W){
    auto&a=rows[k];auto&t=a.t;
    for(int j=0;j<3;j++){
      I l=INT_MAX;
      for(int m=1;m<=r;m++)l=min(l,fl(lookup(t,2,j,m)+w,m));
      s[j]=int(l);
    }
    if(alt){
      for(int j=0;j<3;j++)s[j]-=w;
      w=0;
    }
    for(int z=0;z<2;z++){
      I low=z==1?0:INF;
      for(int j=0;j<3;j++)low=min(low,mmin(z,j,1,r));
      irr[z]=low;
    }
    slope=3*(I(s[0])+s[1]+s[2]-t.d)-w;
    rhs=3*(I(a.F)*Ls+higher(s[0],lower[0],upper[0])+higher(s[1],lower[1],upper[1]));
  }
};
vector<Price> prices[HIGH+1];
void prepare(int left,int right,int h2){
  PH=left;topSector=right;lastBand=h2;
  lower[0]=offs[right-1][0];upper[0]=offs[left][1];
  lower[1]=offs[left][2];upper[1]=offs[right-1][3];
  rows.clear();
  auto put=[&](int b,int c,int x,int s,int d){rows.emplace_back(Mix{b,c,x,s,d},left,right);};
  put(0,0,0,0,0);
  put(1,0,0,0,0);put(0,1,0,0,0);put(0,0,1,0,0);
  put(1,1,0,0,0);put(1,1,2,0,0);
  if(left>=5){put(0,0,0,0,1);put(0,0,0,1,0);}
  for(int r=1;r<=h2;r++){
    auto& pl=prices[r];pl.clear();
    for(int k=0;k<int(rows.size());k++){
      auto&t=rows[k];int W=t.W0;
      set<int> choices;
      if(k==0)choices={3000*r};
      else{
        choices.insert(W);
        int base=accumulate(t.mix.begin(),t.mix.end(),0);
        for(int j=0;j<3;j++){
          I lim=INF;
          for(int m=2;m<=r;m++){
            int g=lookup(t.t,2,j,m),u=lookup(t.t,2,j,1);
            lim=min(lim,fl(g-m*I(u),m-1));
          }
          if(lim<INT_MAX&&lim>=0)choices.insert(int(lim));
        }
        for(int d:{2500,7000,11000,18000,32000}) choices.insert(W+d*base);
      }
      for(int w:choices){
        pl.emplace_back(Price(k,r,w,false));
        if(w>=W&&k&&w==*choices.rbegin())pl.emplace_back(Price(k,r,w,true));
      }
    }
  }
}

using Ticket=array<I,8>;
map<Ticket,int> use;
vector<Ticket> table;
// hint/2 is the local price number. The final bit selects the actual
// assigned mass on a in place of the lower bound from the angle.
int cmd(int r, int hint){
 if(hint<0)return 0;
 const Price& a=prices[r][hint/2];
 Ticket t={a.k,r,a.w,a.s[0],a.s[1],a.s[2],a.irr[0],a.irr[1]};
 if(!use.count(t)){
   use[t]=int(table.size()+1);
   table.push_back(t);
 }
 int l=use[t]*2+hint%2;
 if(l>=8192)throw runtime_error("ticket width");
 return l;
}
int nf=0;
array<Mark,22> ms;
int bottom=12;
int nextQ(int r){return r==lastBand?bottom:r>=130?r-r/4:r>=60?r-12:r>=35?r-6:r>=20?r-3:r>=14?r-1:r;}
struct RuleLine{I slope,rhs;int hint;};
struct Record{
 int r,stop;
 I l,h;
};
Z shift(Z n,int k){return n<<k;}
ofstream stream;
I goals=0,wins=0,numcf=0,countSteps=0,points=0,missing=0;
int maxnf=0,maxp=0;
// Preorder stream. A record also includes the pending state before
// execution and the number of child goals. These give replay checkpoints.
void put(Record rec,Z word,int length,int children){
 if(word<0||word>=shift(1,length))throw runtime_error("instruction too long");
 if(rec.l<0||rec.h>=524288||rec.l>rec.h+5)throw runtime_error("record");
 int stop=(rec.stop<int(primes.size())?primes[rec.stop]:0);
 stream<<word<<" "<<length<<" "<<children<<" "<<rec.r<<" "<<(stop?nextQ(rec.r):0)<<" "<<stop<<" "<<rec.l<<" "<<rec.h;
 for(int i=nf-1;i>=0;i--){
   auto&e=ms[i];
   stream<<" "<<e.p()<<" "<<e.lo()<<" "<<e.j<<" "<<e.l<<" "<<e.u;
 }
 stream<<"\n";goals++;
 maxnf=max(nf,maxnf);
}
Z primeProduct;
Z edge12(int k){
 if(!k)return 0;
 if(k<12){int p[12]={0,0,80,112,128,136,144,148,150,152,154,155};
   return shift(1,p[k]);}
 return shift(k-8,154);
}
void check(const Z& x,const Z& y,const Z& low,const Z& high){
 if(y<low||high<y||x==0||2*x>y||shift(x,160)<edge12(PH)*y||edge12(topSector)*y<shift(x,160))return;
 Z g;
 mpz_gcd(g.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
 if(g!=1)return;
 points++;
 Z d=1,b=y-x;
 for(const Z &a:{x,b,y}){
    Z f,t;
    mpz_gcd(f.get_mpz_t(),a.get_mpz_t(),primeProduct.get_mpz_t());
    d*=f;
    mpz_pow_ui(t.get_mpz_t(),f.get_mpz_t(),215);
    if(t%a!=0)d*=4096;
 }
 if(d*d*d<=y){if(missing<9)cerr<<"needs refinement "<<x<<" "<<y<<endl;missing++;}
}
// D is the determinant. v is a positive magnitude in a column (-v,C).
// Only v is passed to Lean. scan reconstructs the subsequent columns.
void eliminate(Record rec,I lo,I hi,int hint){
   Z R[3]={1,1,1};
   for(int i=0;i<nf;i++){
     Z m;mpz_ui_pow_ui(m.get_mpz_t(),ms[i].p(),ms[i].l);
     R[ms[i].j]*=m;
   }
   Z A=R[0],B=R[1],C=R[2],u=A*B,D=u*C,v,y=0,z=C;
   if(B==1)v=0;
   else{
     if(!mpz_invert(v.get_mpz_t(),A.get_mpz_t(),B.get_mpz_t()))throw runtime_error("inverse");
     v=(B-((v*C)%B))%B;v*=A;
   }
   ++numcf;
   int lanes=int((mpz_sizeinbase(v.get_mpz_t(),2)+15)/16);
   if(lanes>=32)throw runtime_error("vector length");
   put(rec,shift(v,21)+shift(lanes,16)+8*cmd(rec.r,hint)+4,21+16*lanes,0);
   Z Y=shift(1,int(lo/Ls)),U=shift(1,int(ce(hi,Ls)));
   for(int k=0;;k++){
     if(k>=128)throw runtime_error("Euclid steps");
     countSteps++;
     if(!(k%2))check(u,y,Y,U);
     if(u*U*(1+(k%2))<D)break;
     Z w=(v==0?Z(0):Z(u/v));
     u-=w*v;swap(u,v);y+=w*z;swap(y,z);
     if(u*z+v*y!=D)throw runtime_error("determinant");
   }
}
struct Bounds{
 int low=-1,high=-1,cap[3]{-1,-1,-1},area=-1;
};
// Select a layer [q,r] of as-yet unassigned exponents. Revisit that
// layer with a strictly smaller prime limit, or lower r when it is empty.
void visit(int r,int stop,I lo,I hi){
 if(goals>4000000)throw runtime_error("tree exceeds the generation limit");
 Record rec{r,stop,lo,hi};
 I bound[3]{},root=0,V=0;
 int q=nextQ(r),split=-1;
 for(int i=0;i<nf;i++){
   auto& a=ms[i];bound[a.j]+=a.lo()*a.l;root+=a.lo();
   I w=(a.u-a.l)*a.lo();
   if(w>V){split=i;V=w;}
 }
 I D=bound[0]+bound[1]+bound[2];
 lo=max({lo,3*root,bound[0]+lower[0],bound[1]+lower[1],bound[2]});
 if(lo>hi){put(rec,0,16,0);return;}
 I gLo=lo;
 vector<RuleLine> req;
 Bounds hints;
 auto record=[&](){
   if(hints.low>=0){
     put(rec,shift(int(lo),16)+8*cmd(r,hints.low)+1,35,1);rec.l=lo;
   }
   if(hints.high>=0){
     put(rec,shift(int(hi),16)+8*cmd(r,hints.high)+1,35,1);rec.l=lo;rec.h=hi;
   }
 };
 for(int i=0;i<int(prices[r].size());i++){
   auto& P=prices[r][i];
   I S=P.irr[0]*Ls+P.irr[1]*3247;
   for(int n=0;n<nf;n++){
    auto&a=ms[n];
    I e=P.mmin(a.z,a.j,a.l,a.u)-(a.z==2?0:P.irr[a.z]);
    S+=scale(e,a.lo(),a.hi());
   }
   I rhs=P.rhs-3*S,alpha=P.slope;
   for(int v=0;v<2;v++){
    if(v){if(P.s[0]<=0)break;alpha-=3*P.s[0];rhs-=3*P.s[0]*(bound[0]+upper[0]);}
    int hint=2*i+v;
    if(scale(alpha,lo,hi)>rhs){
      if(scale(alpha,gLo,rec.h)>rhs){
        hints.low=hints.high=-1;
      }else if(alpha>=0)hints.high=-1;else hints.low=-1;
      record();put(rec,cmd(r,hint)*8,16,0);wins++;return;
    }
    if(alpha>0&&alpha*hi>rhs){hi=ce(rhs,alpha);hints.high=hint;}
    if(alpha<0&&alpha*lo>rhs){lo=fl(rhs,alpha);hints.low=hint;}
    req.push_back({alpha,rhs,hint});
   }
 }
 record();
 for(int i=0;i<nf;i++){
    auto &a=ms[i];
    int cap=int((hi-lower[a.j]-bound[a.j])/a.lo())+a.l;
    if(cap<a.u){
      put(rec,8*(nf-1-i)+5,8,1);
      int old=a.u;a.u=cap;
      visit(r,stop,lo,hi);
      a.u=old;return;
    }
 }
 I cap[3];
 for(int j=0;j<3;j++)cap[j]=min((hi-lower[j]-bound[j])/q,hi/3-root);
 I acMax=2*hi-lower[0];
 if(acMax+2*Ls<=D){eliminate(rec,lo,hi,-1);return;}
 for(auto& f:req){
   auto& P=prices[r][f.hint/2];
   I room=f.rhs-scale(f.slope,lo,hi);
   if(!(f.hint%2)&&P.s[0]>0){
      I price=3*P.s[0],lim=f.rhs-price*upper[0];
      acMax=min(acMax,ce(lim-scale(f.slope-2*price,lo,hi),price));
      if(acMax+2*Ls<=D){eliminate(rec,lo,hi,f.hint);return;}
   }
   for(int j=0;j<3;j++)if(cap[j]>=lg[2]){
     I t=3*(P.mmin(2,j,q,r)+(j==0&&f.hint%2?q*P.s[0]:0));
     if(t<0)throw runtime_error("negative charge");
     I u=cap[j];
     if(t>0)u=min(u,room/t);
     if(f.slope>0 && t+f.slope*q>0)u=min(u,fl(f.rhs-f.slope*(bound[j]+lower[j]),t+f.slope*q));
     if(u<cap[j]){cap[j]=u;hints.cap[j]=f.hint;}
   }
 }
 if(split>=0 && (r<4 || acMax-D<7*Ls || (r<lastBand&&V>max(12,min(96,r))*Ls))){
   auto&a=ms[split];int u=a.l,v=a.u,m=(u+v)/2;
   put(rec,2+8*(nf-1-split)+256*m,16,2);
   a.u=m;visit(r,stop,lo,hi);
   a.l=m+1;a.u=v;visit(r,stop,lo,hi);
   a.l=u;return;
 }
 if(r<4)throw runtime_error("low exponent gap");
 Z word=3+8*q;
 vector<Mark> children;
 for(int j=0;j<3;j++){
    int last=max(2,min(stop,int(upper_bound(lg.begin(),lg.end(),cap[j])-lg.begin())));
    if(last>=int(primes.size())||last>=128)throw runtime_error("prime range");
    maxp=max(maxp,primes[last]);
    int id=hints.cap[j];
    if(last>=stop || 3*(root+lg[last])>hi || bound[j]+lower[j]+q*lg[last]>hi)id=-1;
    word+=shift(last+128*cmd(r,id),11+20*j);
    for(int z=0;z<min(stop,last);z++){
      bool skip=false;
      for(int i=0;i<nf;i++)if(ms[i].pi==z){skip=true;break;}
      if(skip)continue;
      if(lg[z]*q+bound[j]+lower[j]>hi || (root+lg[z])*3>hi)continue;
      int u=min<I>(r,(hi-lower[j]-bound[j])/lg[z]);
      children.push_back({z,min(z,2),j,q,u});
    }
 }
 put(rec,word,71,1+int(children.size()));
 visit(q-1,int(primes.size()),lo,hi);
 for(auto e:children){
   ms[nf++]=e;
   visit(r,e.pi,lo,hi);
   nf--;
 }
}
int main(){
 begin_search();
 primeProduct=1;
 for(int p=2;p<=4096;p++){
   bool pr=true;
   for(int i=2;i*i<=p;i++)if(p%i==0){pr=false;break;}
   if(pr)primeProduct*=p;
 }
 int cell[]={0,4,5,6,7,8,9,10,12,15,19,24,32,40};
 for(int f=0;f<2;f++){
  int low=f==0?36:51,high=f==0?51:215;
  bottom=f==0?9:20;
  for(int u=0;u<13;u++){
    prepare(cell[u],cell[u+1],high);
    stream.open("sieve"+to_string(f)+"_"+to_string(u)+".txt");
    if(!stream)return 2;
    I n=goals;
    visit(high,int(primes.size()),low*Ls,high*Ls);
    stream.close();
    cout<<"sector "<<u<<" ["<<low<<","<<high<<"] "<<goals-n<<" words, total prices="<<table.size()<<endl;
  }
 }
 stream.open("prices.txt");
 for(auto&t:table){for(auto a:t)stream<<a<<" ";stream<<"\n";}
 stream.close();
 cout<<"total "<<goals<<" denied "<<wins<<" CF "<<numcf<<" scans "<<countSteps<<" points "<<points<<" maxp "<<maxp<<" active "<<maxnf<<" undecided "<<missing<<endl;
 return missing?4:0;
}


// Exact cubic sieve for primitive a+b=c, 2^64 <= c < 2^1200.
// See abc3.pdf, sections 9 to 12. The tables are computed by certificate.py.
// g++ -std=c++17 -O3 sieve.cpp -lgmpxx -lgmp -o sieve.exe
// Decimal bounds are integers. The GMP steps use exact integer arithmetic.
#include <algorithm>
#include <array>

#include <iterator>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#include <numeric>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
using B=int64_t;
using Wide=__int128_t;
constexpr int scale=100000;
constexpr B mult=1000000;
B logscaled(B x,B y){
    // Lower bound with <512 units of error at scale 2^50, for 1<=x/y<=2.
    constexpr B S=B(1)<<50;
    B z=B(Wide(x-y)*S/(x+y)),v=z,t=0;
    for (B j=1; j<41; j+=2) {
        t+=2*v/j;
        v=B(Wide(v)*z/S);v=B(Wide(v)*z/S);
    }
    return t;
}
B bitsdown(int p){
    int k=31-__builtin_clz(unsigned(p));
    static const B ln2=logscaled(2,1);
    return B(k)*scale+B(Wide(logscaled(p,B(1)<<k))*scale/(ln2+512));
}

int maxbits, minbits, cut;
constexpr int comparisons=3;
constexpr int maxexp=1200;
constexpr int sizep=1000000;

constexpr int tail=6;
constexpr int lowerA[]={0,32,16,3};
constexpr int upperA[]={32,16,3,1};
struct Entry {int m;B costs[comparisons][6];};
#include "bounds.inc"
// p is the prime, c selects a,b,c (0,1,2), i indexes the six table columns.
// lo and hi bound the exponent. l is the lower bound for log2(p) in scale units.
struct Factor {int p,c,i,lo,hi;B l;};
vector<int> ps;vector<B> logs;
array<Factor,16> fs;
// ec: individual savings in millionths. rate: lower bound per excess exponent
// when the unassigned exponents are at most m.
B ec[comparisons][6][maxexp+1], rate[comparisons][maxexp+1];
B cnt[301];
int nf,phase;
void init(){
    vector<bool> bad(sizep+1);
    for(int p=2;p<=sizep;++p)if(!bad[p]){
        ps.push_back(p);logs.push_back(bitsdown(p));
        for(int j=p+p;j<=sizep;j+=p)bad[j]=true;
    }
    int ix=0;
    for(int m=1;m<=maxexp;m++){
        while(ix+1<int(size(source))&&source[ix+1].m<=m)++ix;
        for(int a=0;a<comparisons;++a){
            rate[a][m]=m==1?mult:rate[a][m-1];
            for(int j=0;j<6;++j){
                B e=source[ix].costs[a][j];
                if(m>3 && e<ec[a][j][m-1])throw runtime_error("monotonicity");
                ec[a][j][m]=e;
                if(m>1)rate[a][m]=min(rate[a][m],e/(m-1));
            }
        }
    }
}

B ncf=0,nlat=0,nr=0,nmatch=0,npost=0,ntrial=0,nbad=0;
int topmx;
B bm,tm;
Z divs[3],mod_t,Dprod;
void setup(int mx,B h1,B h2) {
    topmx=mx; bm=h1;tm=h2;
    for(auto&x:divs)x=1;
    for(int i=0;i<nf;++i){
        const auto&e=fs[i];
        Z t;
        mpz_ui_pow_ui(t.get_mpz_t(),e.p,e.lo);
        divs[e.c]*=t;
    }
    const auto &A=divs[0], &B0=divs[1], &C=divs[2];
    Dprod=A*B0*C;
    mod_t=0;
    if(A!=1) {
        if(!mpz_invert(mod_t.get_mpz_t(),B0.get_mpz_t(),A.get_mpz_t()))throw runtime_error("inverse");
        mod_t=(mod_t*C)%A;
    }
}
// Keep the leading 21 bits and account for the discarded binary digits.
B lo_log(const Z&n){
    int d=max(0,int(mpz_sizeinbase(n.get_mpz_t(),2))-21);
    Z m=n>>d;
    return B(d)*scale+bitsdown(int(m.get_ui()));
}
B hi_log(const Z&n){
    int d=max(0,int(mpz_sizeinbase(n.get_mpz_t(),2))-21);
    Z m=n>>d;
    return B(d)*scale+bitsdown(int(m.get_ui()+1))+2;
}

struct Left {Z n;B h,lower;};
vector<Left> pending;
B resolved=0,nchecks=0;
void finish_residues(){
    // Prime support already tested through sizep. If two distinct primes
    // remain, their product exceeds the square of the tested bound.
    constexpr int span=1<<20, ceiling=1<<29;
    int lower=sizep;
    while(!pending.empty()){
        vector<Left> next;
        for(auto& a:pending){
            if(3*a.lower>a.h){++resolved;continue;}
            if(3*(a.lower+2*bitsdown(lower))>a.h){
                Z root=a.n;
                if(mpz_perfect_power_p(a.n.get_mpz_t())&&a.n>1){
                    for(int k=2;k<=int(mpz_sizeinbase(a.n.get_mpz_t(),2));++k) {
                        Z x;
                        if(mpz_root(x.get_mpz_t(),a.n.get_mpz_t(),k))root=x;
                    }
                }
                // At most one remaining prime is compatible with the radical cap.
                if(3*(a.lower+lo_log(root))>a.h){++resolved;continue;}
                if(++nbad<=5)cerr<<"not excluded: residual "<<a.n<<" allowance "<<double(a.h/3-a.lower)/scale<<"\n";
                continue;
            }
            next.push_back(a);
        }
        pending.swap(next);
        if(pending.empty())break;
        if(lower>=ceiling)throw runtime_error("prime limit");
        int right=min(lower+span,ceiling);
        vector<unsigned char> flags(right-lower+1);
        for(int p:ps){
            if(p>right/p)break;
            for(int k=(lower/p+1)*p;k<=right;k+=p)flags[k-lower]=1;
        }
        for(int j=1;j<=right-lower;++j){
            if(flags[j])continue;
            int p=lower+j;
            for(auto& a:pending)if(a.n>1){
                ++nchecks;
                if(mpz_divisible_ui_p(a.n.get_mpz_t(),p)){
                    do{mpz_divexact_ui(a.n.get_mpz_t(),a.n.get_mpz_t(),p);}
                    while(mpz_divisible_ui_p(a.n.get_mpz_t(),p));
                    a.lower+=bitsdown(p);
                }
            }
        }
        lower=right;
    }
    cout<<"extra checks "<<nchecks<<" resolved "<<resolved<<" prime bound "<<lower<<endl;
}
// The remaining log cofactor is co, and the known radical has log >= L.
// h is an upper bound. The excess of the unlisted primes costs at least
// rate * (co + L - h/3) for each of the three inequalities.
bool plausible(B h,B S[],B L,B co){
    if(3*L>h || 3*(L*topmx+co)>topmx*h)return false;
    for(int i=0;i<comparisons;++i){
        B allowance=fee[i][phase]*scale+drift[i]*h;
        if(S[i]>allowance||rate[i][topmx]*(3*(co+L)-h)>3*(allowance-S[i]))return false;
    }
    return true;
}
#ifdef ABC_GEOMETRY_TEST
void capture_point(const Z&,const Z&);
#endif
void inspect_point(const Z&a,const Z&c){
#ifdef ABC_GEOMETRY_TEST
    capture_point(a,c);
    return;
#endif
    ++nr;
    if(a<=0 || (a<<upperA[phase])>c || (phase>0&&(a<<lowerA[phase])<c))return;
    B raw=B(mpz_sizeinbase(c.get_mpz_t(),2))-1;
    if(raw*scale>tm || (raw+1)*scale<=bm || raw>=maxbits || raw<minbits)return;
    B h=hi_log(c);
    if(h<bm || lo_log(c)>tm)return;
    const Z b=c-a;
    if (a % divs[0] != 0 || b % divs[1] != 0 || c % divs[2] != 0)
        throw runtime_error("divisibility of the recovered point");
    Z X[3]={a/divs[0],b/divs[1],c/divs[2]};
    if(!X[0]||!X[1]||!X[2]) throw runtime_error("bad divisor");
    B S[comparisons]={},L=0;
    for(int i=0;i<nf;++i){
        const auto&e=fs[i];
        auto&z=X[e.c];
        int m=e.lo;
        while(mpz_divisible_ui_p(z.get_mpz_t(),e.p)){
            if(++m>e.hi)return;
            mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),e.p);
        }
        for(int k=0;k<comparisons;++k)S[k]+=ec[k][e.i][m]*e.l;
        L+=e.l;
    }
    ++nmatch;
    if(!plausible(h,S,L,lo_log(X[0])+lo_log(X[1])+lo_log(X[2])))return;
    if(gcd(a,c)!=1)return;
    ++npost;
    for(int j=0;j<int(ps.size());++j){
        int p=ps[j];
        for(int i=0;i<3;++i){
            auto&z=X[i];
            if(z==1||!mpz_divisible_ui_p(z.get_mpz_t(),p))continue;
            int m=0;
            do{
                mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),p);
                if(++m>topmx)return;
            }while(mpz_divisible_ui_p(z.get_mpz_t(),p));
            L+=logs[j];
            if(3*L>h)return;
            for(int k=0;k<comparisons;++k)S[k]+=ec[k][(p==2?0:p==3?2:4)+(i>0)][m]*logs[j];
        }
        if (p==23||p==101||p==1009||p==10007||p==100003||j+1==int(ps.size())){
            B co=0,lr=L;
            for(auto &z:X)if(z!=1){
                B v=lo_log(z);
                co+=v;
                B inside=max(logs[j],v/topmx);
                if(hi_log(z)<2*logs[j])inside=v;
                else if(!mpz_perfect_power_p(z.get_mpz_t()))inside=max(inside,min(v,2*logs[j]));
                lr+=inside;
            }
            if(3*lr>h||!plausible(h,S,L,co))return;
            if(p==101)++ntrial;
            if(!co)break;
        }
    }
    pending.push_back({X[0]*X[1]*X[2],h,L});
}
// With a=Ax, b=By, c=Cz and y=t*z+A*k, the approximation
// (C-B*t)/(A*B) - k/z = x/(B*z) is strictly below 1/(2*z^2).
// Lower convergents give a as the nonnegative Euclidean remainder.
void cf(int mx,B h1,B h2){
    ++ncf;setup(mx,h1,h2);
    const auto &A=divs[0], &B0=divs[1], &C=divs[2];
    if(Dprod<=(Z(2)<<minbits))return;
    Z old=C-B0*mod_t,den=A*B0,q,r,cz0=C,cz1=0,cz;
    for(bool pos=true;den!=0;pos=!pos){
        mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),old.get_mpz_t(),den.get_mpz_t());
        cz=q*cz1+cz0;
        int bit=int(mpz_sizeinbase(cz.get_mpz_t(),2))-1;
        if(bit>=maxbits || B(bit)*scale>h2)break;
        if(pos && r>0 && B(bit+1)*scale>h1 && 2*r*cz<Dprod)inspect_point(r,cz);
        cz0.swap(cz1);cz1.swap(cz);
        old.swap(den);den.swap(r);
    }
}

Z ab(const Z&x){return x>=0?x:-x;}
Z flo(const Z&a,const Z&b){Z q;mpz_fdiv_q(q.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return q;}
Z cei(const Z&a,const Z&b){Z q;mpz_cdiv_q(q.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return q;}
struct Vec { Z x,y; };
// All integer points lie in the lattice with generators (A*B,0) and
// (C-B*t,C). Scale the two axes as (V*a,U*c) before Gauss reduction.
// No nearest-vector heuristic is used for exclusion.
void enumerate_box(int bit,int gap){
    Z V=Z(1)<<(bit+1);
    Z U=Dprod;
    // 4*xyz/c = 4*a*b/Dprod, b >= c/2 >= 2^(bit-1).
    int shift=gap-1-bit;
    if(shift>=0)U<<=shift;else U>>=-shift;
    Z outer=V>>upperA[phase];
    U=min(U,outer);
    if(U<=0)return;
    Vec u{divs[0]*divs[1],0},v{divs[2]-mod_t*divs[1],divs[2]};
    Z uu=U*U,vv=V*V;
    auto dot=[&](const Vec&a,const Vec&b)->Z{return a.x*b.x*vv+a.y*b.y*uu;};
    while(true){
        if(dot(v,v)<dot(u,u))swap(v,u);
        Z den=dot(u,u),num=dot(u,v);
        if(2*ab(num)<=den)break;
        Z q=flo(2*num+den,2*den);
        v.x-=q*u.x;v.y-=q*u.y;
    }
    // Cramer's rule bounds both integer coordinates in the reduced basis.
    Z r=(ab(u.x)*V+ab(u.y)*U)/Dprod;
    if(!r){
        if(u.y>=(V>>1)&&u.y<V&&u.x>=1&&u.x<=U)inspect_point(u.x,u.y);
        if(-u.y>=(V>>1)&&-u.y<V&&-u.x>=1&&-u.x<=U)inspect_point(-u.x,-u.y);
        return;
    }
    if(r>10000000)throw runtime_error("lattice width");
    Z q=(ab(v.x)*V+ab(v.y)*U)/Dprod;
    long lim=r.get_si();
    for(long j=-lim;j<=lim;++j){
        Z x=j*v.x,y=j*v.y,l=-q,h=q;
        auto bound=[&](const Z&base,const Z&step,const Z&low,const Z&high){
            if(step>0){l=max(l,cei(low-base,step));h=min(h,flo(high-base,step));}
            else if(step<0){h=min(h,flo(low-base,step));l=max(l,cei(high-base,step));}
            else if(base<low||base>high){l=1;h=0;}
        };
        bound(x,u.x,1,U);
        bound(y,u.y,V>>1,V-1);
        if(l>h)continue;
        if(h-l>10000000)throw runtime_error("coefficient width");
        x+=l*u.x;y+=l*u.y;
        for(Z t=l;t<=h;++t){
            inspect_point(x,y);
            x+=u.x;y+=u.y;
        }
    }
}
void lattice(int mx,B h1,B h2,B excess){
    ++nlat;setup(mx,h1,h2);
    int gap=int((excess+scale-1)/scale);
    for(int i=int(h1/scale);i<=min(maxbits-1,int(h2/scale));++i)enumerate_box(i,gap);
}
// Each state fixes some primes and exponent ranges; every unlisted
// exponent is <= mx. All four phases refer to ranges of a/c.
// Bounds are rounded outwards. h1,h2 enclose scale*log2(c).
void visit(int mx,int start,B h1,B h2){
    ++cnt[mx];
    B S[comparisons]={},L=0,sz[3]={0,0,0},dl[3]={0,0,0};
    B widest=0,totalw=0;int split=-1;
    for(int j=0;j<nf;++j){
        const auto&e=fs[j];B m=e.lo;
        for(int a=0;a<comparisons;++a)S[a]+=ec[a][e.i][m]*e.l;
        L+=e.l;sz[e.c]+=(e.l+2)*e.hi;dl[e.c]+=e.l*m;
        B w=(e.hi-e.lo)*(e.l+2);
        totalw+=w;
        if(w>widest){widest=w;split=j;}
    }
    h1=max({h1,3*L,dl[0]+upperA[phase]*scale,dl[1],dl[2]});
    for(int a=0;a<comparisons;++a){
        if(S[a]>fee[a][phase]*scale+drift[a]*h2)return;
        if(drift[a]>0)h1=max(h1,(S[a]-fee[a][phase]*scale)/drift[a]);
    }
    if(h1>h2)return;
    // Necessary conditions for every subset of the three terms.
    B target[3]={sz[0]+lowerA[phase]*B(scale),sz[1]+scale,sz[2]};
    if(phase==0)target[0]=B(2)*maxbits*scale;
    if(target[0]>target[1])swap(target[0],target[1]);
    if(target[1]>target[2])swap(target[1],target[2]);
    if(target[0]>target[1])swap(target[0],target[1]);
    B fixed=0;
    for(B n=1;n<=3;++n){
        fixed+=target[n-1];
        // sum(max(0,h-offset-size)) + radical <= h/3 + (F+dh-S)/beta.
        for(int a=0;a<comparisons;++a){
            B beta=rate[a][mx],b=beta*(3*n-1)-3*drift[a],d=3*(fee[a][phase]*scale-S[a]+beta*(fixed-L));
            if(b>0)h2=min(h2,d/b+1);
            else if(b<0)h1=max(h1,d/b);
            else if(d<0)return;
        }
        // Unassigned powers have exponent at most mx.
        B b=3*n-mx,d=3*(fixed-mx*L);
        if(b>0)h2=min(h2,d/b+1);
        else if(b<0)h1=max(h1,d/b);
        else if(d<0)return;
        if(h1>h2)return;
    }
    // Upper bound in log2 for 4xyz/c.
    B bound=totalw+2*scale-mx*L+((mx-3)*(mx<3?h1:h2)+2)/3;
    for(int a=0;a<comparisons;++a){
        B beta=rate[a][mx], slope=3*drift[a]-2*beta;
        B h=slope<0?h1:h2;
        B val=totalw+2*scale-L+(3*(fee[a][phase]*scale-S[a])+slope*h)/(3*beta)+1;
        bound=min(bound,val);
    }
    if(bound<0){cf(mx,h1,h2);return;}
    // Otherwise first resolve the widest listed exponent interval.
    if(split>=0){
        Factor &e=fs[split];int l=e.lo,u=e.hi,v=(l+u)/2;
        e.hi=v;visit(mx,start,h1,h2);e.hi=u;
        e.lo=v+1;visit(mx,start,h1,h2);e.lo=l;
        return;
    }
    if(mx==tail || (mx<=12 && bound<=9*scale)){lattice(mx,h1,h2,bound);return;}
    // Exhaust the cases with no more powers of exponent mx, then add the
    // smallest remaining prime of exponent mx, trying all placements.
    visit(mx-1,0,h1,h2);
    B maxlog=min((h2/3)-L,h2/mx);
    for(int a=0;a<comparisons;++a){
        B minE=ec[a][0][mx];
        for(int i=1;i<6;i++)minE=min(minE,ec[a][i][mx]);
        maxlog=min(maxlog,(fee[a][phase]*scale+drift[a]*h2-S[a])/minE);
    }
    if(maxlog>=bitsdown(sizep)){if(bound<=15*scale){lattice(mx,h1,h2,bound);return;}throw runtime_error("prime cutoff");}
    for(int j=start;j<int(ps.size())&&logs[j]<=maxlog;++j){
        int p=ps[j];
        bool used=false;
        for(int k=0;k<nf;++k)if(fs[k].p==p){used=true;break;}
        if(used)continue;
        B l=logs[j];
        for(int c=0;c<3;++c){
            if(dl[c]+l*mx+(c==0?upperA[phase]*scale:0)>h2)continue;
            if(nf>=int(fs.size()))throw runtime_error("capacity");
            fs[nf++]={p,c,(p==2?0:p==3?2:4)+(c>0),mx,mx,l};

            visit(mx,j+1,h1,h2);
            --nf;
        }
    }
}
void assign(int i){
    if(i==nf){
        for(phase=0;phase<4;++phase)visit(cut-1,0,B(minbits)*scale,B(maxbits)*scale);
        return;
    }
    auto&e=fs[i];
    for(e.c=0;e.c<3;++e.c){
        e.i=(e.p==2?0:e.p==3?2:4)+(e.c>0);
        assign(i+1);
    }
}
B supcount=0;
void supports(int i,B L){
    ++supcount;
    assign(0);
    // Upper bound for a further prime of multiplicity at least cut.
    B maxlog=B(maxbits)*scale/cut;
    for(int a=0;a<comparisons;++a){
        B minE=ec[a][0][cut];
        for(int u=1;u<6;u++)minE=min(minE,ec[a][u][cut]);
        maxlog=min(maxlog,(fee[a][3]*scale+drift[a]*scale*maxbits)/minE-L);
    }
    if(maxlog>=bitsdown(sizep))throw runtime_error("support bound");
    for(int j=i;j<int(ps.size())&&logs[j]<=maxlog;++j){
        int p=ps[j];B l=logs[j];
        if(nf>=int(fs.size()))throw runtime_error("capacity");
        fs[nf++]={p,0,0,cut,int(B(maxbits)*scale/l),l};
        supports(j+1,L+l);
        --nf;
    }
}

int main(int argc, char** argv){
    // Optional 1-based stage index for separate reproduction.
    const int intervals[][3]={{64,100,9},{100,135,12},{135,200,16},{200,290,19},{290,1200,24}};
    int stage = (argc==1?0:atoi(argv[1]));
    if(argc>2||stage<0||stage>int(size(intervals)))return 2;
    init();
    for(int j=0;j<int(size(intervals));++j){
        if(stage&&j+1!=stage)continue;
        minbits=intervals[j][0];
        maxbits=intervals[j][1];
        cut=intervals[j][2];
        ncf=nlat=nr=nmatch=npost=ntrial=resolved=nchecks=supcount=0;
        fill(begin(cnt),end(cnt),0);
        cout<<"bits ["<<minbits<<","<<maxbits<<") cutoff "<<cut<<endl;
        supports(0,0);
        finish_residues();
        cout<<"supports "<<supcount<<" states "<<accumulate(begin(cnt),end(cnt),B(0))
            <<" cf "<<ncf<<" lattice "<<nlat<<" points "<<nr<<" size_ok "<<nmatch
            <<" after_budget "<<npost<<" trial "<<ntrial<<" unresolved "<<nbad<<endl;
    }
    return nbad?1:0;
}


// Scratch-only wrapper for the pinned Round 5 Taylor enclosure.
#define main round5_original_main
#include "ellipsoid_case3_base.cpp"
#undef main

int main(){
 constexpr long long L[]={268784020074,302273912440,478541509362,
   868835318653,703455923754,-901803191204,154806208661};
 A X[12],yplus[3],yminus[3];
 static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);assert(feclearexcept(FE_ALL_EXCEPT)==0);
 X[3]=9;
 for(int j=0;j<3;j++){
   X[j]=dec(double(L[j])/1e12);
   X[6+j]=dec(double(L[3+j])/1e12);
   yplus[j]=X[3+j]+X[j]*.5;
   yminus[j]=X[3+j]-X[j]*.5;
 }
 X[10]=dec(double(L[6])/1e12);
 A invs=powa(norm2(X),-.5),W=powa(norm2(yplus),-.5)+powa(norm2(yminus),-.5);
 X[9]=-powa((invs+W-1-norm2(X+6)*.25)*3-X[10]*X[10],.5);
 assert((X[9]*X[9]*.5).lo()>.395);
 assert(cross2(X,X+6).lo()>4*(5./32)*(5./32));
 A J[3];
 for(int j=0;j<3;j++) J[j]=(X[(j+1)%3]*X[6+(j+2)%3]-X[(j+2)%3]*X[6+(j+1)%3])*.5;
 J[2]=J[2]+X[10]*6.;
 assert(norm2(J).hi()<2.89);
 dt=1./128; iter=0; which=1; lower=10; maxx=mxerr=0;
 FILE* out=fopen("case3_nodes.txt","w"); assert(out);
 double pe=0,qe=0,ve=0;
 for(int j=0;j<7072;j++) {
   if(j<=3864){
     for(int i=0;i<3;i++)emit(X[i]*(-.5)-scale(X[i+3],1,3),out,pe);
     for(int i=0;i<3;i++)emit(X[i+3],out,qe);
     for(int i=0;i<3;i++)emit(X[i+9],out,ve);
     fputc('\n',out);
   }
   when=j;step(X);
 }
 assert(!ferror(out)); assert(fclose(out)==0);
 printf("Node coordinate radii body 1 %.12g y %.12g V %.12g\n",pe,qe,ve);
 assert(pe<.00000044 && qe<.00000035 && ve<.00000025);
 A r=powa(norm2(X+3),.5), b=dot(X+3,X+9)*powa(norm2(X+3),-.5);
 A e=norm2(X+9)*.5-powa(norm2(X+3),-.5)*3;
 assert(r.lo()>20 && r.hi()<20.02 && b.lo()>.33 && b.hi()<.35);
 assert(e.lo()>-.091 && e.hi()<-.088);
 assert(lower>.29 && maxx<1.23);
 assert(!fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO));
 printf("t=55.25 r [%.12g, %.12g], b [%.12g, %.12g], e [%.12g, %.12g]\n",
        r.lo(),r.hi(),b.lo(),b.hi(),e.lo(),e.hi());
 printf("Minimum mutual distance > %.12g, maximum binary separation < %.12g\n",lower,maxx);
 puts("PASS candidate finite flight; visit and topology not checked");
}

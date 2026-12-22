/* Method 1. All 3^16 colourings of the Clebsch graph (vertices F_2^4, x~y iff x+y in {1,2,4,8,15}); histogram of the
   number of monochromatic edges. Depth-first over the vertices, integer counts only. */
#include <stdio.h>
static int adj[16]; static long long h[41]; static int col[16], best[16], bv=99;
static void go(int v,int m,const int cls[3]){
  if(v==16){h[m]++; if(m<bv){bv=m;for(int i=0;i<16;i++)best[i]=col[i];} return;}
  for(int c=0;c<3;c++){int k[3]={cls[0],cls[1],cls[2]}; k[c]|=1<<v; col[v]=c; go(v+1,m+__builtin_popcount(adj[v]&cls[c]),k);}
}
int main(void){
  int S[5]={1,2,4,8,15}; for(int v=0;v<16;v++)for(int i=0;i<5;i++)adj[v]|=1<<(v^S[i]);
  int z[3]={0,0,0}; go(0,0,z); long long t=0;
  for(int m=0;m<=40;m++)if(h[m]){printf("%2d %lld\n",m,h[m]);t+=h[m];}
  printf("total %lld (3^16 = 43046721)\nminimum %d, colouring",t,bv); for(int i=0;i<16;i++)printf(" %d",best[i]); puts(""); return 0;}

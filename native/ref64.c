#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
double cr_expm1(double);
int main(int argc, char** argv){
  if(argc>2 && !strcmp(argv[1],"bench")){
    long n = atol(argv[2]); uint64_t st=0x9e3779b97f4a7c15ull; double acc=0;
    struct timespec a,b; clock_gettime(CLOCK_MONOTONIC,&a);
    for(long i=0;i<n;i++){ st = st*6364136223846793005ull+1442695040888963407ull;
      double x = (double)(st>>11)*0x1p-53*80.0-40.0; acc += cr_expm1(x);}
    clock_gettime(CLOCK_MONOTONIC,&b);
    printf("cr_expm1 C: %.2f ns/call (acc %g)\n", ((b.tv_sec-a.tv_sec)*1e9+(b.tv_nsec-a.tv_nsec))/n, acc); return 0;}
  char line[64]; uint64_t u;
  while(fgets(line,64,stdin)){ u=strtoull(line,0,16); double x; memcpy(&x,&u,8); double y=cr_expm1(x); memcpy(&u,&y,8); printf("%016llX\n",(unsigned long long)u);}
}

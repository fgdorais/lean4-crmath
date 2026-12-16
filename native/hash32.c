#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
float cr_expm1f(float);
int main(int argc,char**argv){ int a=atoi(argv[1]), b=atoi(argv[2]);
 for(uint32_t blk=a; blk<(uint32_t)b; blk++){ uint64_t h=0;
  for(uint32_t i=0;i<(1u<<20);i++){ uint32_t x=(blk<<20)+i; float f; memcpy(&f,&x,4); float y=cr_expm1f(f); uint32_t r; memcpy(&r,&y,4);
   if((r&0x7fffffff)>0x7f800000) r=0x7fc00000; h = h*0x100000001b3ull + ((uint64_t)r ^ ((uint64_t)x<<32)); }
  printf("%u %llu\n", blk, (unsigned long long)h);} }

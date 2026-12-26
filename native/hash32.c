/* Prints, for each block A <= blk < B of 2^20 binary32 inputs, the same hash of FN's results as
   `crmath-check hash32`. Build with -DFN=cr_xxxf (and -DPAIR for cr_sincosf, which has
   two results). */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#ifdef PAIR
void FN(float, float *, float *);
#else
float FN(float);
#endif
static uint64_t step(uint64_t h, uint32_t x, float y){
  uint32_t r; memcpy(&r, &y, 4);
  if((r & 0x7fffffff) > 0x7f800000) r = 0x7fc00000;
  return h*0x100000001b3ull + ((uint64_t)r ^ ((uint64_t)x<<32));
}
int main(int argc, char **argv){
  if(argc < 3) return 2;
  uint32_t a = atoi(argv[1]), b = atoi(argv[2]);
  for(uint32_t blk = a; blk < b; blk++){
    uint64_t h = 0;
    for(uint32_t i = 0; i < (1u<<20); i++){
      uint32_t x = (blk<<20) + i; float f; memcpy(&f, &x, 4);
#ifdef PAIR
      float s, c; FN(f, &s, &c);
      h = step(step(h, x, s), x, c);
#else
      h = step(h, x, FN(f));
#endif
    }
    printf("%u %llu\n", blk, (unsigned long long)h);
  }
  return 0;
}

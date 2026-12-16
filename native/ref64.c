/* Reads binary64 inputs (one hex bit pattern per line, two for binary functions) from stdin and
   prints FN applied to them. Build with -DFN=cr_xxx (and -DBINARY for binary functions). */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#ifdef BINARY
double FN(double, double);
#else
double FN(double);
#endif
int main(void){
  char line[128];
  while(fgets(line, sizeof line, stdin)){
    char *p = line;
    uint64_t u = strtoull(p, &p, 16); double x; memcpy(&x, &u, 8);
#ifdef BINARY
    uint64_t v = strtoull(p, &p, 16); double y; memcpy(&y, &v, 8);
    double r = FN(x, y);
#else
    double r = FN(x);
#endif
    memcpy(&u, &r, 8); printf("%016llX\n", (unsigned long long)u);
  }
  return 0;
}

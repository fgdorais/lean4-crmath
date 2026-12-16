/* Reads pairs of binary32 inputs (hex bit patterns) from stdin and prints FN applied to them.
   Build with -DFN=cr_xxxf. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
float FN(float, float);
int main(void){
  char line[128];
  while(fgets(line, sizeof line, stdin)){
    char *p = line;
    uint32_t u = strtoul(p, &p, 16), v = strtoul(p, &p, 16); float x, y;
    memcpy(&x, &u, 4); memcpy(&y, &v, 4);
    float r = FN(x, y); memcpy(&u, &r, 4);
    printf("%016llX\n", (unsigned long long)u);
  }
  return 0;
}

# Reference programs built from the vendored CORE-MATH sources:
# ref64-F reads binary64 inputs and prints cr_F results; hash32-F hashes all binary32 results.
CC ?= cc
CFLAGS ?= -O2
CM = core-math

UNARY = expm1 log1p exp exp2 log log2 log10 cbrt sinh cosh tanh asinh acosh atanh asin acos atan \
  sin cos tan
BINARY = hypot atan2 pow

all: $(UNARY:%=ref64-%) $(UNARY:%=hash32-%) $(BINARY:%=ref64-%) $(BINARY:%=ref32-%)

ref64-%: ref64.c $(CM)/binary64/%/*.c
	$(CC) $(CFLAGS) -DFN=cr_$* -o $@ ref64.c $(CM)/binary64/$*/$*.c -lm

ref64-hypot: ref64.c $(CM)/binary64/hypot/hypot.c
	$(CC) $(CFLAGS) -DFN=cr_hypot -DBINARY -o $@ ref64.c $(CM)/binary64/hypot/hypot.c -lm

ref64-atan2: ref64.c $(CM)/binary64/atan2/atan2.c $(CM)/binary64/atan2/tint.h
	$(CC) $(CFLAGS) -DFN=cr_atan2 -DBINARY -o $@ ref64.c $(CM)/binary64/atan2/atan2.c -lm

ref64-pow: ref64.c $(CM)/binary64/pow/pow.c $(CM)/binary64/pow/pow.h $(CM)/binary64/pow/dint.h \
	  $(CM)/binary64/pow/qint.h
	$(CC) $(CFLAGS) -DFN=cr_pow -DBINARY -o $@ ref64.c $(CM)/binary64/pow/pow.c -lm

ref32-%: ref32_2.c $(CM)/binary32/%/*.c
	$(CC) $(CFLAGS) -DFN=cr_$*f -o $@ ref32_2.c $(CM)/binary32/$*/$*f.c -lm

hash32-%: hash32.c $(CM)/binary32/%/*.c
	$(CC) $(CFLAGS) -DFN=cr_$*f -o $@ hash32.c $(CM)/binary32/$*/$*f.c -lm

clean:
	rm -f ref64-* ref32-* hash32-*

.PHONY: all clean

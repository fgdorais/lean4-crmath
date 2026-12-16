# Reference programs built from the vendored CORE-MATH sources:
# ref64-F reads binary64 inputs and prints cr_F results; hash32-F hashes all binary32 results.
CC ?= cc
CFLAGS ?= -O2
CM = core-math

UNARY = expm1 log1p exp exp2 log log2 log10 cbrt sinh cosh tanh asinh acosh atanh

all: $(UNARY:%=ref64-%) $(UNARY:%=hash32-%) ref64-hypot ref32-hypot

ref64-%: ref64.c $(CM)/binary64/%/*.c
	$(CC) $(CFLAGS) -DFN=cr_$* -o $@ ref64.c $(CM)/binary64/$*/$*.c -lm

ref64-hypot: ref64.c $(CM)/binary64/hypot/hypot.c
	$(CC) $(CFLAGS) -DFN=cr_hypot -DBINARY -o $@ ref64.c $(CM)/binary64/hypot/hypot.c -lm

ref32-hypot: ref32_2.c $(CM)/binary32/hypot/hypotf.c
	$(CC) $(CFLAGS) -DFN=cr_hypotf -o $@ ref32_2.c $(CM)/binary32/hypot/hypotf.c -lm

hash32-%: hash32.c $(CM)/binary32/%/*.c
	$(CC) $(CFLAGS) -DFN=cr_$*f -o $@ hash32.c $(CM)/binary32/$*/$*f.c -lm

clean:
	rm -f ref64-* hash32-*

.PHONY: all clean

# Reference programs built from the vendored CORE-MATH sources:
# ref64-F reads binary64 inputs and prints cr_F results; hash32-F hashes all binary32 results.
CC ?= cc
CFLAGS ?= -O2
CM = core-math

all: ref64-expm1 hash32-expm1 ref64-log1p hash32-log1p ref64-hypot ref32-hypot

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

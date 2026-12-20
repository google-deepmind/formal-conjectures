#include <gmpxx.h>
#include <iostream>
int main() {
    mpz_class x;
    unsigned long largest = 0, record = 0;
    for (unsigned long n = 2; n <= 5000000; ++n) {
        x = n;
        unsigned long t = 0;
        while (x >= n) {
            if (++t > 4096) return 1;
            if (mpz_odd_p(x.get_mpz_t())) mpz_pow_ui(x.get_mpz_t(),x.get_mpz_t(),3);
            mpz_sqrt(x.get_mpz_t(),x.get_mpz_t());
        }
        if (x < 1) return 2;
        if (t > largest) {
            largest = t; record = n;
        }
    }
    std::cout << "473 N=5000000 maximum first drop " << largest << " at " << record << '\n';
}

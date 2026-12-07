#include "prime_init_bridge.h"

PyMODINIT_FUNC PyInit__prime_count(void);

PyMODINIT_FUNC PyInit__prime_count(void) {
    return number_compiler_prime_module_create();
}

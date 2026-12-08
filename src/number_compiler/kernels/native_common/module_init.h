#ifndef NUMBER_COMPILER_MODULE_INIT_H
#define NUMBER_COMPILER_MODULE_INIT_H

#include <Python.h>

#ifdef __cplusplus
extern "C" {
#endif
PyObject *number_compiler_reverse_quotients_module_create(void);
PyObject *number_compiler_reflected_multiply_module_create(void);
PyObject *number_compiler_cf_continuant_module_create(void);
PyObject *number_compiler_collatz_carry_module_create(void);
PyObject *number_compiler_prime_module_create(void);
PyObject *number_compiler_comma_decimal_module_create(void);
PyObject *number_compiler_power_quotient_tile_module_create(void);
#ifdef __cplusplus
}
#endif

/* The CPython ABI needs a module-specific PyInit_ symbol. The body is shared
 * by the C translation units while factories retain their C++ ownership. */
#define NUMBER_COMPILER_PYTHON_MODULE(symbol, factory)                         \
    PyMODINIT_FUNC symbol(void);                                               \
    PyMODINIT_FUNC symbol(void) { return factory(); }

#endif

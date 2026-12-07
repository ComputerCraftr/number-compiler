#ifndef NUMBER_COMPILER_PRIME_INIT_BRIDGE_H
#define NUMBER_COMPILER_PRIME_INIT_BRIDGE_H

#include <Python.h> // IWYU pragma: export

#ifdef __cplusplus
extern "C" {
#endif
PyObject *number_compiler_prime_module_create(void);
#ifdef __cplusplus
}
#endif

#endif

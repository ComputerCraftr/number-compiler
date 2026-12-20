import sys

sys.path.insert(0, sys.argv[1])
from number_compiler.sequences.antihydra.mahler_cf_low_period import settled_low_action

settled_low_action(3, 2)
settled_low_action(7, 4)
assert "number_compiler.sequences.antihydra.mahler_cf_low_phase56" not in sys.modules

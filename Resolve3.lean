import CubeTests

namespace Wow199.Resolution
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem noFrame3 (v : Bits) (f : Frame 3 v) : False := by
  have h := f.permitted
  resolve_cert "res3.txt" with (test 3), v,h

#print axioms noFrame3
end Wow199.Resolution

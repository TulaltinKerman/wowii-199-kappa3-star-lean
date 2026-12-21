import CubeTests

namespace Wow199.Resolution
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem noFrame4 (v : Bits) (f : Frame 4 v) : False := by
  have h := f.permitted
  resolve_cert "res4.txt" with (test 4), v,h

#print axioms noFrame4
end Wow199.Resolution

import CubeTests

namespace Wow199.Resolution
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem noFrame5 (v : Bits) (f : Frame 5 v) : False := by
  have h := f.permitted
  resolve_cert "res5.txt" with (test 5), v,h

#print axioms noFrame5
end Wow199.Resolution

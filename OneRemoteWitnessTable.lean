import OneRemoteWitnessCore

namespace Wow199.OneRemote
open Wow199.Zero

-- outside: 1c 1q 2c 3c 4c
theorem witness_00 : Certificate [1] [0, 1, 2, 3, 4, 5] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 1p 2c 3c 4c
theorem witness_01 : Certificate [0, 33] [0, 1, 2, 3, 4, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- outside: 1c 2c 2q 3c 4c
theorem witness_02 : Certificate [2] [0, 1, 2, 3, 4, 5] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 2p 3c 4c
theorem witness_03 : Certificate [0, 34] [0, 1, 2, 3, 4, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 1p 3c 4c qp
theorem witness_04 : Certificate [0, 35] [0, 2, 3, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- outside: 1c 2c 3c 3q 4c
theorem witness_05 : Certificate [4] [0, 1, 2, 3, 4, 5] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 3c 3p 4c
theorem witness_06 : Certificate [0, 36] [0, 1, 2, 3, 4, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 1p 2c 4c qp
theorem witness_07 : Certificate [0, 37] [0, 1, 3, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 2p 4c qp
theorem witness_08 : Certificate [0, 38] [0, 1, 3, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- outside: 1c 2c 3c 4c 4q
theorem witness_09 : Certificate [8] [0, 1, 2, 3, 4, 5] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 3c 4c 4p
theorem witness_10 : Certificate [0, 40] [0, 1, 2, 3, 4, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 1p 2c 3c qp
theorem witness_11 : Certificate [0, 41] [0, 1, 2, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 2p 3c qp
theorem witness_12 : Certificate [0, 42] [0, 1, 2, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 3c 3p qp
theorem witness_13 : Certificate [0, 44] [0, 1, 2, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1p 2p 3p 4p qp
theorem witness_14 : Certificate [0, 47] [0, 1, 2, 3, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- outside: 1c 2c 3c 4c cq
theorem witness_15 : Certificate [16] [0, 1, 2, 3, 4, 5] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 3c 4c cp
theorem witness_16 : Certificate [0, 48] [0, 1, 2, 3, 4, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 2c 3c 4c cp qp
theorem witness_17 : Certificate [0, 49] [1, 2, 3, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 3c 4c cp qp
theorem witness_18 : Certificate [0, 50] [0, 2, 3, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 4c cp qp
theorem witness_19 : Certificate [0, 52] [0, 1, 3, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1c 2c 3c cp qp
theorem witness_20 : Certificate [0, 56] [0, 1, 2, 4, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- gateway: 1p 2p 3p 4p qp
theorem witness_21 : Certificate [0, 63] [0, 1, 2, 3, 5, 6] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 3c 4c cp qp pu
theorem witness_22 : Certificate [0, 51, 67] [2, 3, 4, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 2p 3u qp
theorem witness_23 : Certificate [0, 51, 5] [0, 1, 2, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 2u 3u qp
theorem witness_24 : Certificate [0, 51, 6] [0, 1, 2, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 3c 3u 4c cp qp
theorem witness_25 : Certificate [0, 51, 7] [2, 3, 4, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 2p 4u qp
theorem witness_26 : Certificate [0, 51, 9] [0, 1, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 2u 4u qp
theorem witness_27 : Certificate [0, 51, 10] [0, 1, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 3c 4c 4u cp qp
theorem witness_28 : Certificate [0, 51, 11] [2, 3, 4, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 3u 4u pu
theorem witness_29 : Certificate [0, 51, 76] [0, 1, 2, 3, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 2p 3u 4u
theorem witness_30 : Certificate [0, 51, 13] [0, 1, 2, 3, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 2p 3u 4u qp pu
theorem witness_31 : Certificate [0, 51, 77] [1, 2, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 2u 3u 4u
theorem witness_32 : Certificate [0, 51, 14] [0, 1, 2, 3, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 3u 4u qp pu
theorem witness_33 : Certificate [0, 51, 78] [0, 2, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 3u 4u qp
theorem witness_34 : Certificate [0, 51, 15] [0, 2, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 3c 4c cp cu qp
theorem witness_35 : Certificate [0, 51, 17] [2, 3, 4, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 3c 4c cp cu qp
theorem witness_36 : Certificate [0, 51, 18] [2, 3, 4, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 3c 4c cp cu qp
theorem witness_37 : Certificate [0, 51, 19] [2, 3, 4, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 3u qp pu
theorem witness_38 : Certificate [0, 51, 84] [0, 1, 2, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 2p 3u qp
theorem witness_39 : Certificate [0, 51, 21] [0, 1, 2, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 2u 3u qp
theorem witness_40 : Certificate [0, 51, 22] [0, 1, 2, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 4u qp pu
theorem witness_41 : Certificate [0, 51, 88] [0, 1, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 2p 4u qp
theorem witness_42 : Certificate [0, 51, 25] [0, 1, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 2u 4u qp
theorem witness_43 : Certificate [0, 51, 26] [0, 1, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 3u 4u pu
theorem witness_44 : Certificate [0, 51, 92] [0, 1, 2, 3, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 2p 3u 4u
theorem witness_45 : Certificate [0, 51, 29] [0, 1, 2, 3, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 2p 3u 4u qp pu
theorem witness_46 : Certificate [0, 51, 93] [1, 2, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 2p 2u 3u 4u
theorem witness_47 : Certificate [0, 51, 30] [0, 1, 2, 3, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 3u 4u qp pu
theorem witness_48 : Certificate [0, 51, 94] [0, 2, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- single: 1p 1u 3u 4u qp
theorem witness_49 : Certificate [0, 51, 31] [0, 2, 3, 5, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- same: 1c 1u 1v 3c 4c
theorem witness_50 : Certificate [0, 51, 3, 3] [0, 2, 3, 4, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- same: 1c 2c 3c 3u 3v
theorem witness_51 : Certificate [0, 51, 12, 12] [0, 1, 2, 4, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- same: 1c 2c 4c cu cv
theorem witness_52 : Certificate [0, 51, 20, 20] [0, 1, 3, 4, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- same: 1c 2c 3c cu cv
theorem witness_53 : Certificate [0, 51, 24, 24] [0, 1, 2, 4, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- same: 4c cp cu cv qp
theorem witness_54 : Certificate [0, 51, 23, 23] [3, 4, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- same: 3c cp cu cv qp
theorem witness_55 : Certificate [0, 51, 27, 27] [2, 4, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- A-K: 1p 1u 3v qp uv
theorem witness_56 : Certificate [0, 51, 3, 148] [0, 2, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- A-K: 1p 1u 4v qp uv
theorem witness_57 : Certificate [0, 51, 3, 152] [0, 3, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- A-K: 1u 2u 3v 4v uv
theorem witness_58 : Certificate [0, 51, 3, 156] [0, 1, 2, 3, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-exclusion: 1p 1u 1v 3u qp
theorem witness_59 : Certificate [0, 51, 23, 3] [0, 2, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-exclusion: 4c cp cu qp uv
theorem witness_60 : Certificate [0, 51, 23, 131] [3, 4, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-exclusion: 1u 2u 3u 3v 4v
theorem witness_61 : Certificate [0, 51, 23, 12] [0, 1, 2, 3, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-exclusion: 1p 1u 4v qp uv
theorem witness_62 : Certificate [0, 51, 23, 140] [0, 3, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-exclusion: 1u 2u 3u 3v 4v
theorem witness_63 : Certificate [0, 51, 23, 28] [0, 1, 2, 3, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-exclusion: 1p 1u 4v qp uv
theorem witness_64 : Certificate [0, 51, 23, 156] [0, 3, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-K3: 1p 1u 3u 3v qp
theorem witness_65 : Certificate [0, 51, 23, 20] [0, 2, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-K4: 1u 2u 3u 4v uv
theorem witness_66 : Certificate [0, 51, 23, 152] [0, 1, 2, 3, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-V4: 1p 1u 1v 3u 4v
theorem witness_67 : Certificate [0, 51, 23, 27] [0, 2, 3, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-V4: 3u 4v qp pv uv
theorem witness_68 : Certificate [0, 51, 23, 219] [2, 3, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-V4: 3u 4v qp pu uv
theorem witness_69 : Certificate [0, 51, 87, 155] [2, 3, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- V3-V4: 3u 4v qp pu pv
theorem witness_70 : Certificate [0, 51, 87, 91] [2, 3, 5, 6, 7, 8] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 4c cp cu qp py
theorem witness_71 : Certificate [0, 51, 23, 87, 87, 69] [3, 4, 5, 6, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 4c cp cu qp py
theorem witness_72 : Certificate [0, 51, 23, 87, 87, 70] [3, 4, 5, 6, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 4c cp cu qp py
theorem witness_73 : Certificate [0, 51, 23, 87, 87, 71] [3, 4, 5, 6, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 1y 2u 3u 4y
theorem witness_74 : Certificate [0, 51, 23, 87, 87, 73] [0, 1, 2, 3, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 2u 2y 3u 4y
theorem witness_75 : Certificate [0, 51, 23, 87, 87, 74] [0, 1, 2, 3, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 1v 1w 1y 4y
theorem witness_76 : Certificate [0, 51, 23, 87, 87, 75] [0, 3, 7, 8, 9, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 1v 1w 1y 4y
theorem witness_77 : Certificate [0, 51, 23, 87, 87, 79] [0, 3, 7, 8, 9, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 2p 2u 3u qp py
theorem witness_78 : Certificate [0, 51, 23, 87, 87, 81] [1, 2, 5, 6, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1p 1u 3u qp py
theorem witness_79 : Certificate [0, 51, 23, 87, 87, 82] [0, 2, 5, 6, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 3u 3v qp pv py
theorem witness_80 : Certificate [0, 51, 23, 87, 87, 83] [2, 5, 6, 7, 8, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 4c cu cv cw cy
theorem witness_81 : Certificate [0, 51, 23, 87, 87, 85] [3, 4, 7, 8, 9, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 4c cu cv cw cy
theorem witness_82 : Certificate [0, 51, 23, 87, 87, 86] [3, 4, 7, 8, 9, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 4c cu cv cw cy
theorem witness_83 : Certificate [0, 51, 23, 87, 87, 87] [3, 4, 7, 8, 9, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 1y 2u 3u 4y
theorem witness_84 : Certificate [0, 51, 23, 87, 87, 89] [0, 1, 2, 3, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 2u 2y 3u 4y
theorem witness_85 : Certificate [0, 51, 23, 87, 87, 90] [0, 1, 2, 3, 7, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 1v 1w 1y 4y
theorem witness_86 : Certificate [0, 51, 23, 87, 87, 91] [0, 3, 7, 8, 9, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- triple: 1u 1v 1w 1y 4y
theorem witness_87 : Certificate [0, 51, 23, 87, 87, 95] [0, 3, 7, 8, 9, 10] := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms witness_00
#print axioms witness_01
#print axioms witness_02
#print axioms witness_03
#print axioms witness_04
#print axioms witness_05
#print axioms witness_06
#print axioms witness_07
#print axioms witness_08
#print axioms witness_09
#print axioms witness_10
#print axioms witness_11
#print axioms witness_12
#print axioms witness_13
#print axioms witness_14
#print axioms witness_15
#print axioms witness_16
#print axioms witness_17
#print axioms witness_18
#print axioms witness_19
#print axioms witness_20
#print axioms witness_21
#print axioms witness_22
#print axioms witness_23
#print axioms witness_24
#print axioms witness_25
#print axioms witness_26
#print axioms witness_27
#print axioms witness_28
#print axioms witness_29
#print axioms witness_30
#print axioms witness_31
#print axioms witness_32
#print axioms witness_33
#print axioms witness_34
#print axioms witness_35
#print axioms witness_36
#print axioms witness_37
#print axioms witness_38
#print axioms witness_39
#print axioms witness_40
#print axioms witness_41
#print axioms witness_42
#print axioms witness_43
#print axioms witness_44
#print axioms witness_45
#print axioms witness_46
#print axioms witness_47
#print axioms witness_48
#print axioms witness_49
#print axioms witness_50
#print axioms witness_51
#print axioms witness_52
#print axioms witness_53
#print axioms witness_54
#print axioms witness_55
#print axioms witness_56
#print axioms witness_57
#print axioms witness_58
#print axioms witness_59
#print axioms witness_60
#print axioms witness_61
#print axioms witness_62
#print axioms witness_63
#print axioms witness_64
#print axioms witness_65
#print axioms witness_66
#print axioms witness_67
#print axioms witness_68
#print axioms witness_69
#print axioms witness_70
#print axioms witness_71
#print axioms witness_72
#print axioms witness_73
#print axioms witness_74
#print axioms witness_75
#print axioms witness_76
#print axioms witness_77
#print axioms witness_78
#print axioms witness_79
#print axioms witness_80
#print axioms witness_81
#print axioms witness_82
#print axioms witness_83
#print axioms witness_84
#print axioms witness_85
#print axioms witness_86
#print axioms witness_87
end Wow199.OneRemote

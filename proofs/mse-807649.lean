import OMAStatements.S_mse_807649

theorem OMA.solution : type_of% @OMA.S_mse_807649.main := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rintro x y u v hx hy ⟨c, rfl⟩ ⟨d, rfl⟩ h
  simp only [pow_add] at h ⊢
  have hlt : y ^ d < x ^ c := by
    by_contra hc
    exact absurd h (not_lt.mpr (Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)))
  nlinarith [pow_pos hy d, pow_pos hx c]

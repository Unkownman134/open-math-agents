import OMAStatements.S_mo_378744
open OMA.S_mo_378744

theorem OMA.solution : type_of% @OMA.S_mo_378744.main := by
  have h₁ : ∀ p : Fin 4 × Fin 4, Even (encode p).card := by decide
  have h₂ : ∀ p q : Fin 4 × Fin 4, encode p = encode q → p = q := by decide
  have h₃ : ∀ s : Finset (Fin 5), Even s.card → ∃ p : Fin 4 × Fin 4, encode p = s := by decide
  exact ⟨h₁, h₂, h₃⟩

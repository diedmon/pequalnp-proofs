import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24621 : (∀ (n m : ℕ) (adj : Fin n → Fin n → Bool) (adj' : Fin m → Fin m → Bool) (f : Fin n → Fin m),
  (∀ u v, adj u v = true → adj' (f u) (f v) = true) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  ¬ ∃ c : Fin m → Fin 3, ∀ a b, adj' a b = true → c a ≠ c b) := by
  intro n m adj adj' f hmap hnot hc
  apply hnot
  rcases hc with ⟨c, hc⟩
  refine ⟨fun u => c (f u), ?_⟩
  intro u v huv
  exact hc (f u) (f v) (hmap u v huv)

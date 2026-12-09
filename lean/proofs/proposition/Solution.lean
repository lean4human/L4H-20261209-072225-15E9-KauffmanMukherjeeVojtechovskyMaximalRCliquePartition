import Target

/-- The row x and column y give x * y in Example 5.11, arXiv:2504.09368v1. -/
private def quandleMul (x y : Fin 10) : Fin 10 :=
  ![![0, 0, 5, 9, 6, 2, 4, 0, 0, 3],
    ![1, 1, 6, 1, 5, 4, 2, 8, 7, 1],
    ![5, 6, 2, 2, 2, 0, 1, 9, 2, 7],
    ![9, 3, 3, 3, 8, 7, 3, 5, 4, 0],
    ![6, 5, 4, 8, 4, 1, 0, 4, 3, 4],
    ![2, 4, 0, 7, 1, 5, 5, 3, 5, 5],
    ![4, 2, 1, 6, 0, 6, 6, 6, 9, 8],
    ![7, 8, 9, 5, 7, 3, 7, 7, 1, 2],
    ![8, 7, 8, 4, 3, 8, 9, 1, 8, 6],
    ![3, 9, 7, 0, 9, 9, 8, 2, 6, 9]] x y

private theorem rightTranslationInvolutive :
    ∀ y x : Fin 10, quandleMul (quandleMul x y) y = x := by
  decide +kernel

private def rightTranslation (y : Fin 10) : Equiv.Perm (Fin 10) where
  toFun x := quandleMul x y
  invFun x := quandleMul x y
  left_inv := rightTranslationInvolutive y
  right_inv := rightTranslationInvolutive y

private theorem exampleIsRightRack : IsRightRack rightTranslation := by
  change ∀ x y z : Fin 10,
    quandleMul (quandleMul x y) z = quandleMul (quandleMul x z) (quandleMul y z)
  decide +kernel

private theorem exampleIsConnected : IsConnectedRightRack rightTranslation := by
  have twoSteps : ∀ x y : Fin 10, ∃ a b : Fin 10, quandleMul (quandleMul x a) b = y := by
    decide +kernel
  intro x y
  obtain ⟨a, b, hab⟩ := twoSteps x y
  refine ⟨rightTranslation b * rightTranslation a, ?_, hab⟩
  exact (Subgroup.closure (Set.range rightTranslation)).mul_mem
    (Subgroup.subset_closure ⟨b, rfl⟩) (Subgroup.subset_closure ⟨a, rfl⟩)

private theorem maximalPair (a b : Fin 10)
    (clique : IsRClique rightTranslation {a, b})
    (cannotExtend : ∀ z : Fin 10,
      rightTranslation a * rightTranslation z = rightTranslation z * rightTranslation a →
      rightTranslation b * rightTranslation z = rightTranslation z * rightTranslation b →
      z ∈ ({a, b} : Finset (Fin 10))) :
    IsMaximalRClique rightTranslation {a, b} := by
  refine ⟨clique, ?_⟩
  intro D hD hSub
  apply Finset.Subset.antisymm _ hSub
  intro z hz
  exact cannotExtend z (hD a (hSub (by simp)) z hz) (hD b (hSub (by simp)) z hz)

private theorem maximalZeroOne : IsMaximalRClique rightTranslation {0, 1} := by
  apply maximalPair
  · unfold IsRClique
    decide +kernel
  · decide +kernel

private theorem maximalOneThree : IsMaximalRClique rightTranslation {1, 3} := by
  apply maximalPair
  · unfold IsRClique
    decide +kernel
  · decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨C, _, unique⟩ := h (Fin 10) rightTranslation exampleIsRightRack exampleIsConnected 1
  have h01 : ({0, 1} : Finset (Fin 10)) = C := unique _ ⟨maximalZeroOne, by simp⟩
  have h13 : ({1, 3} : Finset (Fin 10)) = C := unique _ ⟨maximalOneThree, by simp⟩
  exact (by decide : ({0, 1} : Finset (Fin 10)) ≠ {1, 3}) (h01.trans h13.symm)

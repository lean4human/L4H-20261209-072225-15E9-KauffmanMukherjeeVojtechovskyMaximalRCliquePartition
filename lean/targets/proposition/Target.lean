import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-- A right rack specified by its right translations, with operation x * y = R y x. -/
def IsRightRack {Q : Type} (R : Q → Equiv.Perm Q) : Prop :=
  ∀ x y z, R z (R y x) = R (R z y) (R z x)

/-- The right multiplication group acts transitively on the carrier. -/
def IsConnectedRightRack {Q : Type} (R : Q → Equiv.Perm Q) : Prop :=
  ∀ x y : Q, ∃ g ∈ Subgroup.closure (Set.range R), g x = y

/-- In an R-clique every pair of right translations commutes. -/
def IsRClique {Q : Type} (R : Q → Equiv.Perm Q) (C : Finset Q) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, R a * R b = R b * R a

/-- Maximality is with respect to inclusion. -/
def IsMaximalRClique {Q : Type} (R : Q → Equiv.Perm Q) (C : Finset Q) : Prop :=
  IsRClique R C ∧ ∀ D : Finset Q, IsRClique R D → C ⊆ D → D = C

/-- Problem 5.23 of Kauffman, Mukherjee and Vojtěchovský, arXiv:2504.09368v1. -/
def wishpool_target_prop : Prop :=
  ∀ (Q : Type) [Finite Q] [Nonempty Q] (R : Q → Equiv.Perm Q),
    IsRightRack R → IsConnectedRightRack R →
    ∀ x : Q, ∃! C : Finset Q, IsMaximalRClique R C ∧ x ∈ C

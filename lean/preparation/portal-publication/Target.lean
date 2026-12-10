import Mathlib

open Classical

/-- Clockwise distance from site `a` to site `b` on the labelled cycle `ℤ/Lℤ`
(sites are `Fin L`); `b.val + L - a.val` never truncates since `a.val < L`. -/
def bubbleCwDist {L : ℕ} (a b : Fin L) : ℕ := (b.val + L - a.val) % L

/-- note.tex, Sec. 1: a centre set `B` is admissible if every clockwise distance
between distinct centres is at least five. -/
def bubbleAdmissible (L : ℕ) (B : Finset (Fin L)) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b → 5 ≤ bubbleCwDist a b

/-- note.tex, Sec. 1: `D_L(E)` counts admissible centre sets with each centre
labelled `X` (energy `+1`) or `Y` (energy `-1`) of total energy `E`, including the
empty configuration. A labelling is encoded by the subset `S ⊆ B` of `X`-centres,
whose energy is `|S| - (|B| - |S|) = 2|S| - |B|`. -/
noncomputable def bubbleD (L : ℕ) (E : ℤ) : ℕ :=
  ∑ B ∈ (Finset.univ : Finset (Finset (Fin L))).filter (bubbleAdmissible L),
    (B.powerset.filter (fun S => 2 * (S.card : ℤ) - (B.card : ℤ) = E)).card

/-- note.tex: `b_n(E) = binom(n, (n+E)/2)` if `|E| ≤ n` and `n + E` is even, else `0`. -/
def bubbleB (n : ℕ) (E : ℤ) : ℕ :=
  if |E| ≤ (n : ℤ) ∧ Even ((n : ℤ) + E) then Nat.choose n (((n : ℤ) + E) / 2).toNat else 0

def wishpool_target_prop : Prop :=
  ∀ L : ℕ, 5 ≤ L →
    (∀ E : ℤ,
      ((bubbleD L E : ℕ) : ℚ) =
        (if E = 0 then (1 : ℚ) else 0) +
          ∑ n ∈ Finset.Icc 1 (L / 5),
            ((L : ℚ) / (n : ℚ)) * (Nat.choose (L - 4 * n - 1) (n - 1) : ℚ) * (bubbleB n E : ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ L / 5 →
      ∃ A : ℕ,
        (A : ℚ) = ((L : ℚ) / (n : ℚ)) * (Nat.choose (L - 4 * n - 1) (n - 1) : ℚ) ∧
        (A : ℚ) = ((L : ℚ) / ((L : ℚ) - 4 * (n : ℚ))) * (Nat.choose (L - 4 * n) n : ℚ))

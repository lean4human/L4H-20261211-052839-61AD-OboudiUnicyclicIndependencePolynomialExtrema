import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let independent : (Fin n → Fin n → Prop) → Finset (Fin n) → Prop :=
      fun adj S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ adj a b
    let eval : (Fin n → Fin n → Prop) → ℝ → ℝ :=
      fun adj x =>
        Finset.sum (Finset.univ : Finset (Fin n)).powerset (fun S =>
          letI : Decidable (independent adj S) := Classical.propDecidable _
          if independent adj S then x ^ S.card else 0)
    let isConnectedUnicyclic : SimpleGraph (Fin n) → Prop :=
      fun G =>
        let adjacentPair : Fin n × Fin n → Prop := fun e => G.Adj e.1 e.2
        letI : DecidablePred adjacentPair := fun e => Classical.propDecidable _
        G.Connected ∧ ((Finset.univ : Finset (Fin n × Fin n)).filter adjacentPair).card = 2 * n
    let below : (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
      fun f g => ∃ r : ℝ, IsGreatest {x : ℝ | g x = 0} r ∧
        ∀ x ∈ Set.Icc r 0, g x ≤ f x
    let samePolynomial : (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
      fun f g => ∀ x : ℝ, f x = g x
    let undirected : (Fin n → Fin n → Prop) → Fin n → Fin n → Prop :=
      fun rel i j => rel i j ∨ rel j i
    let cycleAdj : Fin n → Fin n → Prop := undirected fun i j =>
      i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)
    let triangleWithPathAdj : Fin n → Fin n → Prop := undirected fun i j =>
      i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 2)
    let triangleWithLeavesAdj : Fin n → Fin n → Prop := undirected fun i j =>
      (i.val = 0 ∧ 0 < j.val) ∨ (i.val = 1 ∧ j.val = 2)
    let hasShape : SimpleGraph (Fin n) → (Fin n → Fin n → Prop) → Prop :=
      fun G adj => ∃ e : Fin n ≃ Fin n, ∀ i j, G.Adj i j ↔ adj (e i) (e j)
    ∀ G : SimpleGraph (Fin n), isConnectedUnicyclic G →
      below (eval cycleAdj) (eval G.Adj) ∧
      below (eval G.Adj) (eval triangleWithLeavesAdj) ∧
      (samePolynomial (eval G.Adj) (eval cycleAdj) ↔
        hasShape G cycleAdj ∨ hasShape G triangleWithPathAdj) ∧
      (samePolynomial (eval G.Adj) (eval triangleWithLeavesAdj) ↔
        hasShape G triangleWithLeavesAdj ∨ (n = 4 ∧ hasShape G cycleAdj))

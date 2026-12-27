import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset Polynomial

namespace ZK

/-! ## Dowód wzmocnienia dowodu przez powtarzanie (Uwaga 2.8) -/
section Repetition
variable {Ch : Type*} [Fintype Ch]

/-- Liczba zaakceptowanych dowodów długości `n`. -/
def wins (acc : List Ch → Ch → Bool) : ℕ → List Ch → ℕ
  | 0, _ => 1
  | n + 1, h => ∑ c ∈ univ.filter (fun c => acc h c = true), wins acc n (h ++ [c])

theorem wins_le (acc : List Ch → Ch → Bool) (k : ℕ)
    (hk : ∀ h, (univ.filter (fun c => acc h c = true)).card ≤ k) :
    ∀ n h, wins acc n h ≤ k ^ n := by
  intro n
  induction n with
  | zero => intro h; simp [wins]
  | succ n ih =>
    intro h
    calc wins acc (n + 1) h
        ≤ ∑ _c ∈ univ.filter (fun c => acc h c = true), k ^ n :=
          sum_le_sum (fun c _ => ih _)
      _ = (univ.filter (fun c => acc h c = true)).card * k ^ n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ k * k ^ n := Nat.mul_le_mul_right _ (hk h)
      _ = k ^ (n + 1) := (pow_succ' k n).symm

end Repetition

/-! ## Dowód wiedzy zerowej dla przykładu 2.14 -/

section Isomorphism
variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

def inst (x₀ x₁ : X) : Bool → X
  | false => x₀
  | true => x₁

/-- Uczciwy dowodzący: zobowiązuje się do `σ • x₀`, i odpowiada na `b`. -/
def respond (φ σ : Γ) : Bool → Γ
  | false => σ
  | true => σ * φ⁻¹

/-- Dowód ścisłości -/
theorem completeness (x₀ x₁ : X) (φ σ : Γ) (h : φ • x₀ = x₁) (b : Bool) :
    respond φ σ b • inst x₀ x₁ b = σ • x₀ := by
  cases b
  · rfl
  · simp [respond, inst, ← h, mul_smul]

/-- Dowód wrażliwości systemu na naiwne powtórzenia, opisane po stwierdzeniu 2.15. -/
theorem special_soundness (x₀ x₁ y : X) (ρ₀ ρ₁ : Γ)
    (h₀ : ρ₀ • x₀ = y) (h₁ : ρ₁ • x₁ = y) : (ρ₁⁻¹ * ρ₀) • x₀ = x₁ := by
  rw [mul_smul, h₀, ← h₁, inv_smul_smul]

/-- Dowód solidności -/
theorem soundness (x₀ x₁ y : X) (no : ¬ ∃ φ : Γ, φ • x₀ = x₁) (b b' : Bool)
    (hb : ∃ ρ : Γ, ρ • inst x₀ x₁ b = y) (hb' : ∃ ρ : Γ, ρ • inst x₀ x₁ b' = y) :
    b = b' := by
  obtain ⟨ρ, h⟩ := hb
  obtain ⟨ρ', h'⟩ := hb'
  cases b <;> cases b'
  · rfl
  · exact (no ⟨_, special_soundness x₀ x₁ y ρ ρ' h h'⟩).elim
  · exact (no ⟨_, special_soundness x₀ x₁ y ρ' ρ h' h⟩).elim
  · rfl

/-- Dowód perfekcyjnej wiedzy zerowej -/
def simEquiv (x₀ x₁ : X) (φ : Γ) (h : φ • x₀ = x₁) (V : X → Bool) :
    Γ ≃ {p : Bool × Γ // V (p.2 • inst x₀ x₁ p.1) = p.1} where
  toFun σ := ⟨(V (σ • x₀), respond φ σ (V (σ • x₀))), by
    simp only [completeness x₀ x₁ φ σ h]⟩
  invFun p := match p.val.1 with
    | false => p.val.2
    | true => p.val.2 * φ
  left_inv σ := by
    cases hb : V (σ • x₀) <;> simp [hb, respond]
  right_inv := by
    rintro ⟨⟨b, τ⟩, hp⟩
    cases b
    · apply Subtype.ext
      have : V (τ • x₀) = false := hp
      simp [this, respond]
    · apply Subtype.ext
      have e : (τ * φ) • x₀ = τ • x₁ := by rw [mul_smul, h]
      have : V ((τ * φ) • x₀) = true := by rw [e]; exact hp
      simp [this, respond]

/-- Bijekcja zachowuje transkrypt dowodu. -/
theorem simEquiv_transcript (x₀ x₁ : X) (φ : Γ) (h : φ • x₀ = x₁) (V : X → Bool)
    (σ : Γ) :
    let p := (simEquiv x₀ x₁ φ h V σ).val
    (p.2 • inst x₀ x₁ p.1, p.2) = (σ • x₀, respond φ σ (V (σ • x₀))) := by
  simp [simEquiv, completeness x₀ x₁ φ σ h]

/-- Symulator zwraca `⊥` z prawdopodobieństwem 1/2 (Definicja 2.12). -/
theorem sim_success_half [Fintype Γ] (x₀ x₁ : X) (φ : Γ)
    (h : φ • x₀ = x₁) (V : X → Bool) :
    2 * Fintype.card {p : Bool × Γ // V (p.2 • inst x₀ x₁ p.1) = p.1}
      = Fintype.card (Bool × Γ) := by
  rw [← Fintype.card_congr (simEquiv x₀ x₁ φ h V), Fintype.card_prod, Fintype.card_bool]

end Isomorphism

/-! ## Dowód istnienia systemu dowodowego z wiedzą zerową dla każdego L ∈ NP -/
namespace NP

abbrev Colour := Fin 3

structure Graph where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  E : Finset (V × V)

attribute [instance] Graph.fin Graph.dec

def Proper (G : Graph) (c : G.V → Colour) : Prop := ∀ e ∈ G.E, c e.1 ≠ c e.2
def Colourable (G : Graph) : Prop := ∃ c, Proper G c

/-- Redukcja do 3-kolorowania dla dowolnego `L`. -/
structure Reduction {X : Type} (L : X → Prop) where
  graph : X → Graph
  correct : ∀ x, L x ↔ Colourable (graph x)

/-- Widok weryfikującego w jednej rundzie. -/
abbrev Obs (G : Graph) := (G.V × G.V) × Colour × Colour

def Coins (α : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => α × Coins α n

abbrev Distinct := {p : Colour × Colour // p.1 ≠ p.2}

/-- Model weryfikującego, zakładamy że może on próbować oszukiwać
używając swojej wiedzy z poprzednich rund. -/
structure Verifier (G : Graph) where
  pick : List (Obs G) → G.V × G.V
  valid : ∀ h, pick h ∈ G.E

/-- Interakcja dowodzącego i weryfikującego. -/
def real (G : Graph) (ψ : G.V → Colour) (W : Verifier G) :
    (n : ℕ) → List (Obs G) → Coins (Equiv.Perm Colour) n → List (Obs G)
  | 0, h, _ => h
  | n + 1, h, (π, rest) =>
      let e := W.pick h
      real G ψ W n (h ++ [(e, π (ψ e.1), π (ψ e.2))]) rest

/-- Model symulatora - wykorzystuje losowe kolory w każdej rundzie. -/
def sim (G : Graph) (W : Verifier G) :
    (n : ℕ) → List (Obs G) → Coins Distinct n → List (Obs G)
  | 0, h, _ => h
  | n + 1, h, (p, rest) =>
      sim G W n (h ++ [(W.pick h, p.val.1, p.val.2)]) rest

/-- Permutacje odpowiadają odpowiednim parom. -/
theorem pair_bijective (x y : Colour) (hxy : x ≠ y) :
    Function.Bijective (fun π : Equiv.Perm Colour =>
      (⟨(π x, π y), fun h => hxy (π.injective h)⟩ : Distinct)) := by
  revert x y
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

noncomputable def pairEquiv (x y : Colour) (hxy : x ≠ y) :
    Equiv.Perm Colour ≃ Distinct :=
  Equiv.ofBijective _ (pair_bijective x y hxy)

theorem sim_failure_third :
    3 * Fintype.card Distinct = 2 * Fintype.card (Colour × Colour) := by decide

/-- Dowód wiedzy zerowej -/
theorem zero_knowledge (G : Graph) (ψ : G.V → Colour) (hψ : Proper G ψ)
    (W : Verifier G) :
    ∀ (n : ℕ) (h : List (Obs G)),
      ∃ f : Coins (Equiv.Perm Colour) n ≃ Coins Distinct n,
        ∀ c, real G ψ W n h c = sim G W n h (f c) := by
  intro n
  induction n with
  | zero => intro h; exact ⟨Equiv.refl PUnit, fun _ => rfl⟩
  | succ n ih =>
    intro h
    let e := W.pick h
    let p := pairEquiv (ψ e.1) (ψ e.2) (hψ e (W.valid h))
    let next := fun π : Equiv.Perm Colour => h ++ [(e, π (ψ e.1), π (ψ e.2))]
    choose g hg using fun π => ih (next π)
    refine ⟨Equiv.prodShear p g, ?_⟩
    rintro ⟨π, rest⟩
    exact hg π rest

/-! ### Ścisłość -/

/-- Nieuczciwy dowodzący wykorzystujący zobowiązania z poprzednich rund. -/
abbrev Prover (G : Graph) := List (G.V × G.V) → G.V → Colour

/-- Liczba rund, w których dowód został zaakceptowany -/
def wins (G : Graph) (P : Prover G) : ℕ → List (G.V × G.V) → ℕ
  | 0, _ => 1
  | n + 1, h =>
      ∑ e ∈ G.E.filter (fun e => P h e.1 ≠ P h e.2), wins G P n (h ++ [e])

theorem round_bound (G : Graph) (no : ¬ Colourable G) (c : G.V → Colour) :
    (G.E.filter (fun e => c e.1 ≠ c e.2)).card ≤ G.E.card - 1 := by
  have : ¬ ∀ e ∈ G.E, c e.1 ≠ c e.2 := fun h => no ⟨c, h⟩
  have hex : ∃ e ∈ G.E, c e.1 = c e.2 := by
    by_contra hc
    exact this (fun e he heq => hc ⟨e, he, heq⟩)
  obtain ⟨e, he, heq⟩ := hex
  have hsub : G.E.filter (fun e => c e.1 ≠ c e.2) ⊂ G.E :=
    filter_ssubset.2 ⟨e, he, fun hne => hne heq⟩
  have := card_lt_card hsub
  omega

theorem wins_le (G : Graph) (no : ¬ Colourable G) (P : Prover G) :
    ∀ n h, wins G P n h ≤ (G.E.card - 1) ^ n := by
  intro n
  induction n with
  | zero => intro h; simp [wins]
  | succ n ih =>
    intro h
    calc wins G P (n + 1) h
        ≤ ∑ _e ∈ G.E.filter (fun e => P h e.1 ≠ P h e.2), (G.E.card - 1) ^ n :=
          sum_le_sum (fun e _ => ih _)
      _ = (G.E.filter (fun e => P h e.1 ≠ P h e.2)).card * (G.E.card - 1) ^ n := by
          simp
      _ ≤ (G.E.card - 1) * (G.E.card - 1) ^ n :=
          Nat.mul_le_mul_right _ (round_bound G no (P h))
      _ = (G.E.card - 1) ^ (n + 1) := (pow_succ' _ n).symm

theorem bernoulli (k n : ℕ) : k ^ n * (k + 1 + n) ≤ (k + 1) ^ n * (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : k * (k + 1 + (n + 1)) ≤ (k + 1 + n) * (k + 1) := by
      have : (k + 1 + n) * (k + 1) = k * (k + 1 + (n + 1)) + (n + 1) := by ring
      omega
    calc k ^ (n + 1) * (k + 1 + (n + 1))
        = k ^ n * (k * (k + 1 + (n + 1))) := by rw [pow_succ, mul_assoc]
      _ ≤ k ^ n * ((k + 1 + n) * (k + 1)) := Nat.mul_le_mul_left _ step
      _ = (k ^ n * (k + 1 + n)) * (k + 1) := (mul_assoc _ _ _).symm
      _ ≤ ((k + 1) ^ n * (k + 1)) * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = (k + 1) ^ (n + 1) * (k + 1) := by rw [← pow_succ]

/-- `2·|E|` rund dają błąd solidności nie większy niż 1/3. -/
theorem amplify (m : ℕ) (hm : 0 < m) : 3 * (m - 1) ^ (2 * m) ≤ m ^ (2 * m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := bernoulli k (2 * (k + 1))
  rw [Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  refine le_trans ?_ h
  rw [mul_comm 3, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-! ### Dowód twierdzenia -/

theorem np_has_zero_knowledge_proof {X : Type} (L : X → Prop) (R : Reduction L) :
    ∀ x, let G := R.graph x
         let n := 2 * G.E.card
      -- ścisłość: Uczciwy dowodzący zawsze przeprowadza poprawny dowód
      (L x → ∃ ψ : G.V → Colour, ∀ π : Equiv.Perm Colour, ∀ e ∈ G.E,
          π (ψ e.1) ≠ π (ψ e.2)) ∧
      -- solidność: nieuczciwy dowodzący jest wykrywany z prawdopodobieństwem 1/3
      (¬ L x → ∀ P : Prover G, 3 * wins G P n [] ≤ G.E.card ^ n) ∧
      /- wiedza zerowa: weryfikator nie otrzymuje dodaktowej
      wiedzy o sekrecie, stąd ich widoki są symulowalne -/
      (L x → ∃ ψ : G.V → Colour, ∀ W : Verifier G,
          ∃ f : Coins (Equiv.Perm Colour) n ≃ Coins Distinct n,
            ∀ c, real G ψ W n [] c = sim G W n [] (f c)) := by
  intro x G n
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    obtain ⟨ψ, hψ⟩ := (R.correct x).1 hx
    exact ⟨ψ, fun π e he h => hψ e he (π.injective h)⟩
  · intro hx P
    have no : ¬ Colourable G := fun h => hx ((R.correct x).2 h)
    have hm : 0 < G.E.card := by
      rw [card_pos, ← ne_empty_iff_nonempty]
      intro h0
      exact no ⟨fun _ => 0, by simp [Proper, h0]⟩
    exact le_trans (Nat.mul_le_mul_left 3 (wins_le G no P n [])) (amplify _ hm)
  · intro hx
    obtain ⟨ψ, hψ⟩ := (R.correct x).1 hx
    exact ⟨ψ, fun W => zero_knowledge G ψ hψ W n []⟩

end NP

/-! ## Kolorowanie grafów (Konstrukcja 2.19)-/
section Colouring
variable {Vx : Type*} {k : ℕ}

def Proper (E : Finset (Vx × Vx)) (c : Vx → Fin k) : Prop :=
  ∀ e ∈ E, c e.1 ≠ c e.2

theorem colouring_completeness (E : Finset (Vx × Vx)) (ψ : Vx → Fin k)
    (h : Proper E ψ) (π : Equiv.Perm (Fin k)) : Proper E (π ∘ ψ) :=
  fun e he heq => h e he (π.injective heq)

/-- Jeśli poprawne kolorowanie nieistniej to możliwe jest przejście tylko
`|E| - 1` wyzwań. -/
theorem colouring_soundness (E : Finset (Vx × Vx))
    (no : ¬ ∃ c : Vx → Fin k, Proper E c) (c : Vx → Fin k) :
    (E.filter (fun e => c e.1 ≠ c e.2)).card ≤ E.card - 1 := by
  have : ¬ Proper E c := fun h => no ⟨c, h⟩
  unfold Proper at this
  push Not at this
  obtain ⟨e, he, heq⟩ := this
  have hsub : E.filter (fun e => c e.1 ≠ c e.2) ⊂ E :=
    filter_ssubset.2 ⟨e, he, fun hne => hne heq⟩
  have := card_lt_card hsub
  omega

/-- Po permutacji kolorów, każda para kolorów jest wybierana z równym prawopodobieństwem,
niezależnie od sekretnego kolorowania. -/
theorem revealed_pair_uniform (x y a b a' b' : Fin k) (hab : a ≠ b) (hab' : a' ≠ b') :
    (univ.filter (fun π : Equiv.Perm (Fin k) => π x = a ∧ π y = b)).card =
    (univ.filter (fun π : Equiv.Perm (Fin k) => π x = a' ∧ π y = b')).card := by
  obtain ⟨σ, ha, hb⟩ : ∃ σ : Equiv.Perm (Fin k), σ a = a' ∧ σ b = b' := by
    let τ := Equiv.swap a a'
    have h1 : a' ≠ τ b := by
      intro h
      apply hab
      apply τ.injective
      rw [show τ a = a' from Equiv.swap_apply_left _ _]
      exact h
    refine ⟨τ.trans (Equiv.swap (τ b) b'), ?_, ?_⟩
    · simp only [Equiv.trans_apply]
      rw [show τ a = a' from Equiv.swap_apply_left _ _]
      exact Equiv.swap_apply_of_ne_of_ne h1 hab'
    · simp [Equiv.trans_apply]
  apply card_equiv (Equiv.mulLeft σ)
  intro π
  simp [← ha, ← hb]

end Colouring

/-! ## Konstrukcja zobowiązań (Definicja 2.18) -/
section Commitment
variable {S R : Type*} [Fintype S] [Fintype R] [AddCommGroup R] [DecidableEq R]

theorem binding (C : S → R) :
    (univ.filter (fun r => ∃ s s', C s = C s' + r)).card ≤ Fintype.card S ^ 2 := by
  have hsub : univ.filter (fun r => ∃ s s', C s = C s' + r) ⊆
      (univ : Finset (S × S)).image (fun p => C p.1 - C p.2) := by
    intro r hr
    obtain ⟨s, s', h⟩ := (mem_filter.1 hr).2
    exact mem_image.2 ⟨(s, s'), mem_univ _, by simp [h]⟩
  refine le_trans (card_le_card hsub) (le_trans card_image_le ?_)
  simp [sq]

end Commitment

/-! ## Lemat Schwartza–Zippela (Lemat 3.1) -/
section SZ
variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

theorem schwartz_zippel {n : ℕ} (f : MvPolynomial (Fin n) R) (hf : f ≠ 0)
    (S : Finset R) :
    ((Fintype.piFinset fun _ => S).filter fun x => MvPolynomial.eval x f = 0).card
        / (S.card : ℚ≥0) ^ n ≤ f.totalDegree / S.card :=
  MvPolynomial.schwartz_zippel_totalDegree hf S

end SZ

/-! ## Konstrukcja kwadratowych programów arytmetycznych -/
section QAP
variable {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (r : ι → F) (A B C : ι → κ → F)

/-- Świadek spełnia wszystkie ograniczenia. -/
def Sat (s : κ → F) : Prop :=
  ∀ j, (∑ i, A j i * s i) * (∑ i, B j i * s i) = ∑ i, C j i * s i

noncomputable def target : F[X] := Lagrange.nodal univ r

noncomputable def combine (M : ι → κ → F) (s : κ → F) : F[X] :=
  ∑ i, Polynomial.C (s i) * Lagrange.interpolate univ r (fun j => M j i)

noncomputable def residual (s : κ → F) : F[X] :=
  combine r A s * combine r B s - combine r C s

theorem eval_combine (hr : Function.Injective r) (M : ι → κ → F) (s : κ → F) (j : ι) :
    (combine r M s).eval (r j) = ∑ i, M j i * s i := by
  unfold combine
  rw [eval_finsetSum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [eval_mul, eval_C,
    Lagrange.eval_interpolate_at_node (fun j => M j i) hr.injOn (mem_univ j), mul_comm]

/-- Ograniczenia są spełnione wtedy i tylko wtegy gdy `t` dzieli `U·V − W`. -/
theorem sat_iff_dvd (hr : Function.Injective r) (s : κ → F) :
    Sat A B C s ↔ target r ∣ residual r A B C s := by
  have ev : ∀ j, (residual r A B C s).eval (r j) =
      (∑ i, A j i * s i) * (∑ i, B j i * s i) - ∑ i, C j i * s i := by
    intro j; simp [residual, eval_combine r hr]
  constructor
  · intro h
    refine prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hr).set_pairwise _) (fun j _ => ?_)
    rw [dvd_iff_isRoot, IsRoot.def, ev, h j, sub_self]
  · intro h j
    have h1 : X - Polynomial.C (r j) ∣ residual r A B C s :=
      dvd_trans (dvd_prod_of_mem (fun i => X - Polynomial.C (r i)) (mem_univ j))
        (by unfold target Lagrange.nodal at h; exact h)
    rw [dvd_iff_isRoot, IsRoot.def, ev] at h1
    exact sub_eq_zero.1 h1

theorem natDegree_combine (hr : Function.Injective r) (M : ι → κ → F) (s : κ → F) :
    (combine r M s).natDegree ≤ Fintype.card ι - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  refine le_trans (natDegree_C_mul_le _ _) ?_
  refine natDegree_le_iff_degree_le.2 ?_
  simpa using Lagrange.degree_interpolate_le (fun j => M j i) (s := univ) hr.injOn

/-- Dla niepoprawnego świadka, nie więcej niż `2m − 2` punktów spełnia wymaganie,
gdzie `m` to liczba bramek w obwodzie -/
theorem point_check_soundness [DecidableEq F] (hr : Function.Injective r)
    (hm : 2 ≤ Fintype.card ι) (s : κ → F) (bad : ¬ Sat A B C s)
    (h : F[X]) (hh : h.natDegree ≤ Fintype.card ι - 2) (S : Finset F) :
    (S.filter (fun z => (combine r A s).eval z * (combine r B s).eval z
        = (combine r C s).eval z + (target r).eval z * h.eval z)).card
      ≤ 2 * Fintype.card ι - 2 := by
  set D := residual r A B C s - target r * h with hD
  have hne : D ≠ 0 := by
    intro h0
    apply bad
    rw [sat_iff_dvd r A B C hr]
    exact ⟨h, sub_eq_zero.1 h0⟩
  have ht : (target r).natDegree = Fintype.card ι := by
    simp [target, Lagrange.natDegree_nodal]
  have hdeg : D.natDegree ≤ 2 * Fintype.card ι - 2 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans natDegree_mul_le ?_
        have := natDegree_combine r hr A s
        have := natDegree_combine r hr B s
        omega
      · have := natDegree_combine r hr C s
        omega
    · refine le_trans natDegree_mul_le ?_
      omega
  refine le_trans (card_le_degree_of_subset_roots ?_) hdeg
  intro z hz
  have hz' := (mem_filter.1 (Finset.mem_def.2 hz)).2
  rw [mem_roots hne, IsRoot.def, hD]
  simp only [residual, eval_sub, eval_mul]
  rw [hz']; ring

end QAP

/- Poprawność funkcji parowania -/
section Pairing
variable {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
variable [AddCommGroup GT] [Module F GT]

theorem pairing_check (e : G →ₗ[F] G →ₗ[F] GT) (g : G) (hg : e g g ≠ 0)
    (a b c d x y : F) :
    e (a • g) (b • g) = e (c • g) (d • g) + e (x • g) (y • g)
      ↔ a * b = c * d + x * y := by
  have key : ∀ a b : F, e (a • g) (b • g) = (a * b) • e g g := by
    intro a b
    simp [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [key, key, key, ← add_smul]
  exact (smul_left_injective F hg).eq_iff

end Pairing

/-! ## Weryfikator dla protokołu Pinochhio (konstrukcja 3.10) -/
section Pinocchio
variable {F : Type*} [Field F]

structure Trapdoor (F : Type*) where
  (α βu βv βw γ : F)

structure Pf (F : Type*) where
  (U U' V V' W W' H H' K : F)

/-- Równości (3.3)–(3.8). Przez `T` oznaczamy `t(z)`. -/
def Accepts (τ : Trapdoor F) (T : F) (p : Pf F) : Prop :=
  p.U' = τ.α * p.U ∧ p.V' = τ.α * p.V ∧ p.W' = τ.α * p.W ∧ p.H' = τ.α * p.H ∧
  p.K * τ.γ = p.U * (τ.βu * τ.γ) + p.V * (τ.βv * τ.γ) + p.W * (τ.βw * τ.γ) ∧
  p.U * p.V = p.W + T * p.H

/-- Dowodzący przesyła `a, b, c` i wartość `h`. -/
def mk (τ : Trapdoor F) (a b c h : F) : Pf F :=
  ⟨a, τ.α * a, b, τ.α * b, c, τ.α * c, h, τ.α * h, τ.βu * a + τ.βv * b + τ.βw * c⟩

theorem accepts_mk (τ : Trapdoor F) (T a b c h : F) (e : a * b = c + T * h) :
    Accepts τ T (mk τ a b c h) :=
  ⟨rfl, rfl, rfl, rfl, by simp only [mk]; ring, e⟩

/-- Wprowadzenie wiedzy zerowej w konstrukcji. -/
def masked (τ : Trapdoor F) (T a b c h δu δv δw : F) : Pf F :=
  mk τ (a + δu * T) (b + δv * T) (c + δw * T)
    (h + δu * b + δv * a + δu * δv * T - δw)

theorem masked_accepted (τ : Trapdoor F) (T a b c h δu δv δw : F)
    (e : a * b = c + T * h) : Accepts τ T (masked τ T a b c h δu δv δw) := by
  apply accepts_mk
  linear_combination e

/-- Symulator zna `T`, ale nie zna świadka. -/
def simulate (τ : Trapdoor F) (T x y w : F) : Pf F :=
  mk τ x y w ((x * y - w) / T)

def shift (a T : F) (hT : T ≠ 0) : F ≃ F where
  toFun δ := a + δ * T
  invFun x := (x - a) / T
  left_inv δ := by simp [hT]
  right_inv x := by simp [hT]

/-- Dowód perfekcyjnej wiedzy zerowej. -/
theorem perfect_zk (τ : Trapdoor F) (T a b c h : F) (hT : T ≠ 0)
    (e : a * b = c + T * h) :
    ∃ f : F × F × F ≃ F × F × F, ∀ d,
      masked τ T a b c h d.1 d.2.1 d.2.2
        = simulate τ T (f d).1 (f d).2.1 (f d).2.2 := by
  refine ⟨(shift a T hT).prodCongr ((shift b T hT).prodCongr (shift c T hT)), ?_⟩
  rintro ⟨δu, δv, δw⟩
  have hq : ((a + δu * T) * (b + δv * T) - (c + δw * T)) / T
      = h + δu * b + δv * a + δu * δv * T - δw := by
    rw [div_eq_iff hT]
    linear_combination e
  simp [masked, simulate, shift, hq]

/-- Dowód ścisłości. -/
theorem pinocchio_completeness {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (r : ι → F) (hr : Function.Injective r) (A B C : ι → κ → F) (s : κ → F)
    (hs : Sat A B C s) (τ : Trapdoor F) (z δu δv δw : F) :
    ∃ h : F[X], Accepts τ ((target r).eval z)
      (masked τ ((target r).eval z) ((combine r A s).eval z) ((combine r B s).eval z)
        ((combine r C s).eval z) (h.eval z) δu δv δw) := by
  obtain ⟨h, hh⟩ := (sat_iff_dvd r A B C hr s).1 hs
  refine ⟨h, masked_accepted _ _ _ _ _ _ _ _ _ ?_⟩
  have := congrArg (Polynomial.eval z) hh
  simp only [residual, eval_sub, eval_mul] at this
  linear_combination this

end Pinocchio

/-! ## Przykład 3.11 -/
section Example
variable {R : Type*} [CommRing R]

def A₀ : Fin 2 → Fin 6 → ℤ := ![![0,1,0,0,0,0], ![0,0,0,1,1,0]]
def B₀ : Fin 2 → Fin 6 → ℤ := ![![0,0,1,0,0,0], ![1,0,0,0,0,0]]
def C₀ : Fin 2 → Fin 6 → ℤ := ![![0,0,0,0,1,0], ![0,0,0,0,0,1]]
def s₀ : Fin 6 → ℤ := ![1,3,4,5,12,17]

example : ∀ j, (∑ i, A₀ j i * s₀ i) * (∑ i, B₀ j i * s₀ i) = ∑ i, C₀ j i * s₀ i := by
  decide

example (x : R) :
    (14 * x - 11) * (-3 * x + 7) - (5 * x + 7) = -42 * ((x - 1) * (x - 2)) := by
  ring

end Example

end ZK

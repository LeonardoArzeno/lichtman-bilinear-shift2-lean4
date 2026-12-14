/-
# Histórias genuínas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Item (c) da etapa 1.3: numa história com memória de peso
  não nulo (peso de nascimento verdadeiro [p | x]) os estados são estados de passeio (∏t | x).

DEFINIÇÕES
  estDe σ h = o estado (v, t) de um estado com memória σ com ∏t | x.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `prodTup_dvd` : entradas que dividem x ⟹ ∏t | x (primos distintos).
  * `ini_ne`, `fim_ne`, `transM_ne`, `fatorChega_um` : o que um fator não nulo impõe.
  * `linP_self`, `dvd_de_linP` : linP p v = p ⟺ p | x(v).
  * `genuino_passo`, `genuino` : numa história de peso não nulo, em todo tempo as entradas da tupla
    dividem x e as retas guardadas são os próprios primos.

HIPÓTESES (não provadas aqui)
  * `HipSup` em `prodTup_dvd`; peso não nulo onde indicado.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1); o peso é o do momento com nascimentos verdadeiros.
-/
import H13Registros
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. O produto da tupla divide x quando cada entrada divide -/

theorem prodTup_dvd (HS : O.HipSup) {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n) {x : ℕ}
    (h : ∀ i j, t i j ∣ x) : prodTup t ∣ x := by
  classical
  have hinj : Set.InjOn (fun ij : O.J × Fin n => t ij.1 ij.2)
      (Finset.univ : Finset (O.J × Fin n)) := by
    rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ hab
    simp only at hab
    have hi : a1 = b1 := int_unico HS ((mem_Tup.mp ht a1).1 a2)
      (by rw [hab]; exact (mem_Tup.mp ht b1).1 b2)
    subst hi
    have := (mem_Tup.mp ht a1).2 hab
    rw [this]
  have e : prodTup t = ∏ p ∈ (Finset.univ : Finset (O.J × Fin n)).image
      (fun ij => t ij.1 ij.2), p := by
    rw [Finset.prod_image hinj]
    unfold prodTup
    rw [← Fintype.prod_prod_type']
  rw [e]
  apply Finset.prod_primes_dvd
  · intro p hp
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact (prime_of_mem_Pint ((mem_Tup.mp ht i).1 j)).prime
  · intro p hp
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact h i j

theorem SM_condEst {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) : O.condEst Dd s.1.1 := by
  have h := SM_caixa s
  unfold caixaV at h
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
  exact ⟨h1, h2, (mem_SM s).2.2⟩

/-- O estado de passeio de um estado com memória cuja tupla divide `x`. -/
def estDe {Dd : ℝ} {B : ℕ} (σ : O.SM Dd B) (h : prodTup σ.1.2.1 ∣ σ.1.1.1) : O.estados Dd :=
  ⟨(σ.1.1, σ.1.2.1), mem_estados.mpr ⟨SM_condEst σ, (mem_SM σ).1, h⟩⟩

/-! ## 2. Fatores não nulos -/

open Classical in
theorem ini_ne {v₀ : ℕ × ℕ} {σ : O.EstM} (h : O.ini bwVerd v₀ σ ≠ 0) :
    σ.1 = v₀ ∧ σ.2.2 = ∅ ∧ ∀ i j, σ.2.1 i j ∣ v₀.1 := by
  unfold ini at h
  split_ifs at h with hc
  · refine ⟨hc.1, hc.2, fun i j => ?_⟩
    have hp := (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ _)
    have hq := (Finset.prod_ne_zero_iff.mp hp) j (Finset.mem_univ _)
    unfold bwVerd at hq
    by_contra hnd
    rw [if_neg hnd, zero_div] at hq
    exact hq rfl
  · exact absurd rfl h

open Classical in
theorem fim_ne {v₀ : ℕ × ℕ} {σ : O.EstM} (h : O.fim v₀ σ ≠ 0) : σ.1 = v₀ ∧ σ.2.2 = ∅ := by
  unfold fim at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

open Classical in
theorem transM_ne {bw : ℕ → ℕ × ℕ → ℝ} {Dd : ℝ} {σ : O.EstM} {c : O.Escolha} {σ' : O.EstM}
    (h : O.transM bw Dd σ c σ' ≠ 0) :
    O.condT Dd σ c σ' ∧ (∀ i : O.J, fatorChega bw σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1 ≠ 0) := by
  have hc : O.condT Dd σ c σ' := by
    by_contra hn; apply h; unfold transM; rw [if_neg hn]
  refine ⟨hc, fun i hi => h ?_⟩
  unfold transM
  rw [if_pos hc, Finset.prod_eq_zero (Finset.mem_univ i) hi]
  simp

open Classical in
theorem fatorChega_um {P : Finset (ℕ × ℕ)} {a : ℕ} {v' : ℕ × ℕ}
    (h : fatorChega bwVerd P a v' ≠ 0) : fatorChega bwVerd P a v' = 1 := by
  unfold fatorChega bwVerd at *
  split_ifs at h ⊢ <;> simp_all

theorem linP_self {p : ℕ} {v : ℕ × ℕ} (h : (p : ℤ) ∣ (v.1 : ℤ)) : linP p v = p := by
  unfold linP; rw [if_pos h]

theorem dvd_de_linP {p : ℕ} (hp : 0 < p) {v : ℕ × ℕ} (h : linP p v = p) : (p : ℤ) ∣ (v.1 : ℤ) := by
  by_contra hn
  unfold linP at h
  rw [if_neg hn] at h
  have : NeZero p := ⟨hp.ne'⟩
  have := ZMod.val_lt ((v.2 : ZMod p) * ((v.1 : ZMod p))⁻¹)
  omega

/-! ## 3. Histórias genuínas -/

open Classical in
/-- **Um passo de peso não nulo preserva "genuíno"**: as entradas dividem `x` e as retas guardadas
são os próprios primos. -/
theorem genuino_passo {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B)
    (h : O.transM bwVerd Dd s.1 c s'.1 ≠ 0)
    (hd : ∀ i j, s.1.2.1 i j ∣ s.1.1.1) (hl : ∀ q ∈ s.1.2.2, q.2 = q.1) :
    (∀ i j, s'.1.2.1 i j ∣ s'.1.1.1) ∧ (∀ q ∈ s'.1.2.2, q.2 = q.1) := by
  obtain ⟨hcT, hf⟩ := transM_ne h
  obtain ⟨hc, _, _, hdv, hm, _, _⟩ := hcT
  have hcop := (mem_SM s).2.2
  constructor
  · intro i j
    rcases Fin.eq_self_or_eq_succAbove (c.1 i) j with hj | ⟨j₀, hj⟩
    · rw [hj]
      have hfi := hf i
      unfold fatorChega at hfi
      by_cases hpend : ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
      · rw [if_pos hpend] at hfi
        obtain ⟨ℓ, hℓ⟩ := hpend
        have hall : ∀ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 → ℓ = linP (s'.1.2.1 i (c.1 i)) s'.1.1 := by
          by_contra hn; apply hfi; rw [if_neg hn]
        have h1 := hall ℓ hℓ
        have h2 : ℓ = s'.1.2.1 i (c.1 i) := hl _ hℓ
        have hp : 0 < s'.1.2.1 i (c.1 i) :=
          (prime_of_mem_Pint ((mem_Tup.mp (mem_SM s').1 i).1 (c.1 i))).pos
        have := dvd_de_linP hp (by rw [← h1, h2])
        exact_mod_cast this
      · rw [if_neg hpend] at hfi
        unfold bwVerd at hfi
        by_contra hn
        rw [if_neg hn] at hfi
        exact hfi rfl
    · rw [hj]
      have hkeep : s'.1.2.1 i ((c.1 i).succAbove j₀) = s.1.2.1 i ((c.1 i).succAbove j₀) := by
        have := congrFun (congrFun hc.1 i) j₀
        simpa [dPos, Fin.removeNth] using this
      rw [hkeep]
      set q := s.1.2.1 i ((c.1 i).succAbove j₀) with hq
      have hqp : q.Prime := prime_of_mem_Pint ((mem_Tup.mp (mem_SM s).1 i).1 _)
      have hqd : q ∣ prodTup (dPos s.1.2.1 c.1) := by
        unfold prodTup
        have h1 : q ∣ ∏ l, dPos s.1.2.1 c.1 i l := by
          have : dPos s.1.2.1 c.1 i j₀ = q := by simp [dPos, Fin.removeNth, hq]
          rw [← this]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j₀)
        exact h1.trans (Finset.dvd_prod_of_mem (fun i => ∏ l, dPos s.1.2.1 c.1 i l)
          (Finset.mem_univ i))
      have hqdet : (q : ℤ) ∣ detN s.1.1 s'.1.1 := (Int.natCast_dvd_natCast.mpr hqd).trans hdv
      have hqx : (q : ℤ) ∣ (s.1.1.1 : ℤ) := Int.natCast_dvd_natCast.mpr (hd i _)
      have hyx : (q : ℤ) ∣ (s.1.1.2 : ℤ) * (s'.1.1.1 : ℤ) := by
        have e : (s.1.1.2 : ℤ) * (s'.1.1.1 : ℤ) =
            (s.1.1.1 : ℤ) * (s'.1.1.2 : ℤ) - detN s.1.1 s'.1.1 := by unfold detN; ring
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_left hqx _) hqdet
      rcases (Nat.prime_iff_prime_int.mp hqp).dvd_or_dvd hyx with hy | hx'
      · exfalso
        have hy' : q ∣ s.1.1.2 := Int.natCast_dvd_natCast.mp hy
        have hx' : q ∣ s.1.1.1 := hd i _
        have hg : q ∣ Nat.gcd s.1.1.1 s.1.1.2 := Nat.dvd_gcd hx' hy'
        rw [Nat.Coprime.gcd_eq_one hcop] at hg
        have := Nat.dvd_one.mp hg
        exact hqp.one_lt.ne' this
      · exact Int.natCast_dvd_natCast.mp hx'
  · intro q hq
    rw [hm] at hq
    unfold memNova at hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hl q (Finset.mem_filter.mp h1).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact linP_self (by exact_mod_cast hd i (c.1 i))

open Classical in
/-- **Uma história de peso não nulo é genuína** em todos os tempos. -/
theorem genuino {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ} (F : Fin (N + 1) → O.SM Dd B)
    (G : Fin N → O.Escolha) (h0 : O.ini bwVerd v₀ (F 0).1 ≠ 0)
    (hT : ∀ e : Fin N, O.transM bwVerd Dd (F e.castSucc).1 (G e) (F e.succ).1 ≠ 0) :
    ∀ k (hk : k ≤ N), (∀ i j, (F ⟨k, by omega⟩).1.2.1 i j ∣ (F ⟨k, by omega⟩).1.1.1) ∧
      (∀ q ∈ (F ⟨k, by omega⟩).1.2.2, q.2 = q.1) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨hv, hP, hdv⟩ := ini_ne h0
    refine ⟨fun i j => ?_, fun q hq => ?_⟩
    · have := hdv i j
      rw [← hv] at this
      exact this
    · exact absurd hq (by rw [show (F ⟨0, by omega⟩) = F 0 from rfl, hP]; exact Finset.notMem_empty q)
  | succ m ih =>
    intro hk
    obtain ⟨hd, hl⟩ := ih (by omega)
    exact genuino_passo (F ⟨m, by omega⟩) (G ⟨m, by omega⟩) (F ⟨m + 1, by omega⟩)
      (hT ⟨m, by omega⟩) hd hl

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.prodTup_dvd
#print axioms H1Lichtman.DadosOp.genuino

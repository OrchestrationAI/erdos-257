module

public import Proof257Part1

@[expose] public section

/- Harmonic257 -/
section
namespace E257.Sieve
noncomputable section
open Finset Real

def harmonic (s : Finset ℕ) := ∑ d ∈ s, (d:ℝ)⁻¹
def Down (s : Finset ℕ) : Prop := ∀ d ∈ s, 0 < d ∧ ∀ a : ℕ, a ∣ d → a ∈ s
def tau (d : ℕ) : ℝ := ↑d.divisors.card
theorem harm_nn (s : Finset ℕ) : 0 ≤ harmonic s :=
  sum_nonneg fun _ _ => by positivity

theorem down_interval (n : ℕ) : Down (Icc 1 n) := by
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  exact ⟨h₁,fun a ha => mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ha h₁,(Nat.le_of_dvd h₁ ha).trans h₂⟩⟩

theorem harmonic_lower (n : ℕ) :
    log (n+1:ℝ) ≤ harmonic (Icc 1 n) := by
  have h := sum_Ico_sub (fun n : ℕ => log n) (show 1 ≤ n+1 by omega)
  try dsimp only at h
  rw [Ico_add_one_right_eq_Icc,Nat.cast_add,Nat.cast_one,log_one,sub_zero] at h
  rw [← h]
  refine sum_le_sum fun i hi => ?_
  have h1 : (0:ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
  rw [Nat.cast_add,Nat.cast_one,← log_div (by positivity) h1.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

theorem harmonic_upper (n : ℕ) (hn : 1 ≤ n) :
    harmonic (Icc 1 n) ≤ 1 + log n := by
  induction n,hn using Nat.le_induction with
  | base => simp [harmonic]
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (div_pos hp (show 0 < (n:ℝ)+1 by positivity))
    rw [log_div hp.ne' (by positivity)] at h
    have hh : (n:ℝ)/(n+1)-1 = -(n+1:ℝ)⁻¹ := by field_simp; ring
    rw [hh] at h
    unfold harmonic at *
    rw [sum_Icc_succ_top (by omega) _,Nat.cast_add,Nat.cast_one]
    linarith

theorem harmonic_floor_lower (x : ℝ) (hx : 0 < x) :
    log x ≤ harmonic (Icc 1 ⌊x⌋₊) :=
  (log_le_log hx (Nat.lt_floor_add_one x).le).trans (harmonic_lower _)
theorem harmonic_floor_upper (x : ℝ) (hx : 1 ≤ x) :
    harmonic (Icc 1 ⌊x⌋₊) ≤ 1+log x := by
  have hn := Nat.floor_pos.mpr hx
  exact (harmonic_upper _ hn).trans (add_le_add_right (log_le_log
    (by exact_mod_cast hn) (Nat.floor_le (zero_le_one.trans hx))) _)

theorem two_le_tau {d : ℕ} (hd : 0 < d) :
    (2:ℝ)^d.primeFactors.card ≤ tau d := by
  have ht : 2^d.primeFactors.card ≤ d.divisors.card := by
    rw [Nat.card_divisors hd.ne',← prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p h
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.succ_le_succ (hp.factorization_pos_of_dvd hd.ne' hpd)
  unfold tau
  exact_mod_cast ht

theorem tau_le_self (n : ℕ) : tau n ≤ n :=
  Nat.cast_le.mpr (Nat.card_divisors_le_self n)

theorem tau_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  have h : 1 ≤ n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
  unfold tau; exact_mod_cast h

theorem divisor_weight {s : Finset ℕ} (hs : Down s) :
    ∑ d ∈ s, (2:ℝ)^d.primeFactors.card / d ≤ (harmonic s)^2 := by
  let f : ℕ × ℕ → ℝ := fun z => (z.1:ℝ)⁻¹ * (z.2:ℝ)⁻¹
  have hsub : (s.biUnion (fun d => d.divisorsAntidiagonal)) ⊆ s ×ˢ s := by
    intro z hz
    obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact mem_product.mpr ⟨(hs d hd).2 z.1 ⟨z.2,he.symm⟩,
      (hs d hd).2 z.2 ⟨z.1,he.symm.trans (mul_comm _ _)⟩⟩
  have hdis : (s : Set ℕ).PairwiseDisjoint (fun d => d.divisorsAntidiagonal) := by
    intro d _ e _ hde
    exact disjoint_left.mpr fun z hz he => hde
      ((Nat.mem_divisorsAntidiagonal.mp hz).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp he).1)
  have hb : ∑ z ∈ s ×ˢ s, f z = (harmonic s)^2 := by
    simp only [f,sum_product,harmonic,sq,sum_mul,mul_sum]
    exact sum_comm
  rw [← hb]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold f; positivity))
  rw [sum_biUnion hdis]
  refine sum_le_sum fun d hd => ?_
  have hh : tau d ≤ (d.divisorsAntidiagonal.card:ℝ) := by
    unfold tau
    rw [← Nat.image_fst_divisorsAntidiagonal]
    exact Nat.cast_le.mpr card_image_le
  have he : ∑ z ∈ d.divisorsAntidiagonal, f z =
      (d.divisorsAntidiagonal.card:ℝ) * (d:ℝ)⁻¹ := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have ht := (Nat.mem_divisorsAntidiagonal.mp hz).1
    simp only [f,← mul_inv,← Nat.cast_mul,ht]
  rw [he,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((two_le_tau (hs d hd).1).trans hh) (by positivity)

theorem harmonic_mul {s t : Finset ℕ} (hc : ∀ d ∈ s, ∀ a ∈ t, Nat.Coprime d a)
    (hd : ∀ d ∈ s, 0 < d) (ht : ∀ a ∈ t, 0 < a)
    {n : ℕ} (hn : ∀ d ∈ s, ∀ a ∈ t, d*a ≤ n) :
    harmonic s * harmonic t ≤ harmonic (Icc 1 n) := by
  let f : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hsub : (s ×ˢ t).image f ⊆ Icc 1 n := by
    intro z hz
    obtain ⟨⟨d,a⟩,hhz,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hhz
    exact mem_Icc.mpr ⟨Nat.mul_pos (hd d h1) (ht a h2),hn d h1 a h2⟩
  have hj : Set.InjOn f ↑(s ×ˢ t) := by
    rintro ⟨d,a⟩ h₁ ⟨e,b⟩ h₂ he
    obtain ⟨hd₁,ha⟩ := mem_product.mp h₁
    obtain ⟨he₁,hb⟩ := mem_product.mp h₂
    change d*a = e*b at he
    have hde := (hc d hd₁ b hb).dvd_of_dvd_mul_right (show d ∣ e*b from ⟨a,he.symm⟩)
    have hed := (hc e he₁ a ha).dvd_of_dvd_mul_right (show e ∣ d*a from ⟨b,he⟩)
    obtain rfl := Nat.dvd_antisymm hde hed
    rw [Nat.eq_of_mul_eq_mul_left (hd d hd₁) he]
  unfold harmonic
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hj,sum_product]
  simp only [f,Nat.cast_mul,mul_inv,sum_mul,mul_sum]
  exact le_of_eq sum_comm
end
end E257.Sieve
end

/- RoughWeight257 -/
section
namespace E257.Sieve
noncomputable section
open Finset Real
open scoped Classical
variable {s t : Finset ℕ} {p B g : ℕ}

def strip (s t : Finset ℕ) := s.filter fun d => ∀ p ∈ t, ¬p ∣ d

theorem strip_down (hs : Down s) (t : Finset ℕ) : Down (strip s t) := by
  intro d hd
  obtain ⟨h,ht⟩ := mem_filter.mp hd
  exact ⟨(hs d h).1,fun a ha => mem_filter.mpr ⟨(hs d h).2 _ ha,
    fun p hp hpa => ht p hp (hpa.trans ha)⟩⟩

theorem strip_one (hs : Down s) (hp : 2 ≤ p) :
    ((p:ℝ)-1)*harmonic s ≤ p * harmonic (s.filter fun d => ¬ p ∣ d) := by
  let r := s.filter (fun d => p ∣ d)
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hj : Set.InjOn (fun d => d/p) ↑r := by
    intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (p*·) he).trans hb')
  have hsub : r.image (· / p) ⊆ s := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact (hs d h1).2 _ (Nat.div_dvd_of_dvd h2)
  have hpart : (p:ℝ) * harmonic r ≤ harmonic s := by
    unfold harmonic
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    rw [sum_image hj,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have he := Nat.mul_div_cancel' (mem_filter.mp hd).2
    have hc : (d:ℝ) = (p:ℝ)*↑(d/p) := by exact_mod_cast he.symm
    nth_rw 1 [hc]
    rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hp'.ne',one_mul]
  have htotal : harmonic r + harmonic (s.filter fun d => ¬p ∣ d) = harmonic s :=
    sum_filter_add_sum_filter_not s (fun d => p ∣ d) _
  rw [← htotal] at hpart ⊢
  linarith

theorem strip_initial (hs : Down s) (hb : 1 ≤ B) :
    harmonic s ≤ B * harmonic (strip s (Icc 2 B)) := by
  induction B,hb using Nat.le_induction with
  | base => simp [strip]
  | succ B hb ih =>
    have h : strip s (Icc 2 (B+1)) =
        (strip s (Icc 2 B)).filter fun d => ¬ (B+1) ∣ d := by
      ext d
      have he : Icc 2 (B+1) = insert (B+1) (Icc 2 B) := by
        ext z; simp only [mem_Icc,mem_insert]; omega
      simp [strip,he,and_comm,and_left_comm]
    rw [h]
    apply ih.trans
    simpa using strip_one (strip_down hs (Icc 2 B)) (p:=B+1) (by omega)

theorem strip_primes (hs : Down s) (ht : ∀ p ∈ t, p.Prime) :
    harmonic s ≤ 2^t.card * harmonic (strip s t) := by
  induction t using Finset.induction_on with
  | empty => simp [strip]
  | @insert p t hp ih =>
    have hpr := ht p (mem_insert_self _ _)
    have hd := strip_one (strip_down hs t) hpr.two_le
    have hh : strip s (insert p t) = (strip s t).filter (fun d => ¬ p ∣ d) := by
      ext d; simp [strip,and_comm,and_left_comm]
    rw [hh,card_insert_of_notMem hp,pow_succ,mul_assoc]
    apply (ih (fun i hi => ht i (mem_insert_of_mem hi))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have h2 := harm_nn ((strip s t).filter (fun d => ¬p ∣ d))
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)-1 by linarith)
    nlinarith

/-- Direct replacement for the analytic Euler product estimate. The allowed
    small primes are removed by division. The remaining reciprocal sum is
    bounded by multiplying by every integer up to the sieve cutoff. -/
theorem rough_weight {z Y : ℝ} (hs : Down s) (hb : 1 ≤ B) (hg : 0 < g)
    (hy : 1 ≤ Y) (hz : 1 < z) (hsize : ∀ d ∈ s, (d:ℝ) ≤ Y)
    (hex : ∀ d ∈ s, ∀ p : ℕ, p.Prime → p ∣ d → B < p → (p:ℝ) ≤ z → p ∣ g) :
    harmonic s ≤ B * tau g * ((1 + log Y + log z)/log z) := by
  let st := strip s (Icc 2 B)
  let t := strip st g.primeFactors
  have hst := strip_down hs (Icc 2 B)
  have ht : Down t := strip_down hst _
  have hsub : t ⊆ s := by
    intro x hx; exact (mem_filter.mp (mem_filter.mp hx).1).1
  have hc : ∀ d ∈ t, ∀ a ∈ Icc 1 ⌊z⌋₊, Nat.Coprime d a := by
    intro d hd a ha
    by_contra hn
    obtain ⟨p,hp,hpd,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have h1 := (mem_filter.mp hd).2
    have h2 := (mem_filter.mp (mem_filter.mp hd).1).2
    have hp' : B < p := lt_of_not_ge fun h => h2 p (mem_Icc.mpr ⟨hp.two_le,h⟩) hpd
    have h3 : (p:ℝ) ≤ z := (Nat.cast_le.mpr ((Nat.le_of_dvd (mem_Icc.mp ha).1 hpa).trans
      (mem_Icc.mp ha).2)).trans (Nat.floor_le (zero_le_one.trans hz.le))
    have hpg := hex _ (hsub hd) p hp hpd hp' h3
    exact h1 p (Nat.mem_primeFactors.mpr ⟨hp,hpg,hg.ne'⟩) hpd
  have hpos := zero_lt_one.trans_le hy
  have hpos' := zero_lt_one.trans hz
  have hyz := one_le_mul_of_one_le_of_one_le hy hz.le
  have aux : harmonic t ≤ (1 + log Y + log z)/log z := by
    apply (le_div_iff₀ (log_pos hz)).mpr
    refine le_trans (mul_le_mul_of_nonneg_left (harmonic_floor_lower _ hpos') (harm_nn _)) ?_
    rw [add_assoc,← log_mul hpos.ne' hpos'.ne']
    refine le_trans ?_ (harmonic_floor_upper _ hyz)
    refine harmonic_mul hc (fun d hd => (ht d hd).1) (fun _ ha => (mem_Icc.mp ha).1) ?_
    intro d hd a ha
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul (hsize _ (hsub hd))
      ((Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le hpos'.le))
      (by positivity) hpos.le
  rw [mul_assoc]
  refine (strip_initial hs hb).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (strip_primes hst (t:=g.primeFactors)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)).trans ?_
  exact mul_le_mul (two_le_tau hg) aux (harm_nn _) (zero_le_one.trans (tau_ge_one hg))
end
end E257.Sieve
end

/- AffineMean257 -/
section
namespace E257.Sieve
open Real Finset
open scoped Classical
noncomputable section

def val (a W x : ℕ) := a + W*x
def quotient (a W x : ℕ) := val a W x / Nat.gcd a W

def possible (S : Finset ℕ) (y : ℕ → ℕ) (Y : ℝ) :=
  (Icc 1 ⌊Y⌋₊).filter fun d => ∃ x ∈ S, d ∣ y x

variable {a W m n : ℕ} {S : Finset ℕ} {Y err : ℝ} {y : ℕ → ℕ}

theorem in_possible (d : ℕ) :
    d ∈ possible S y Y ↔ (1 ≤ d ∧ d ≤ ⌊Y⌋₊) ∧ ∃ x ∈ S, d ∣ y x := by
  simp only [possible,mem_filter,mem_Icc]

theorem possible_down (S : Finset ℕ) (y : ℕ → ℕ) (Y : ℝ) : Down (possible S y Y) := by
  intro d hd
  obtain ⟨h1,x,hx,h2⟩ := (in_possible _).mp hd
  refine ⟨h1.1,fun k hk => (in_possible _).mpr ⟨?_,x,hx,hk.trans h2⟩⟩
  exact ⟨Nat.pos_of_dvd_of_pos hk h1.1,(Nat.le_of_dvd h1.1 hk).trans h1.2⟩

theorem val_factor (a W x : ℕ) : val a W x = Nat.gcd a W * quotient a W x := by
  unfold quotient val
  exact (Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left a W)
    ((Nat.gcd_dvd_right a W).trans (dvd_mul_right _ _)))).symm

theorem quotient_eq (hw : 0 < W) (a x : ℕ) :
    quotient a W x = a / Nat.gcd a W + W / Nat.gcd a W * x := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a hw)
  rw [← val_factor, mul_add,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rfl

theorem quotient_coprime (hw : 0 < W) (a x : ℕ) :
    (quotient a W x).Coprime (W/Nat.gcd a W) := by
  rw [quotient_eq hw,mul_comm (W/_),Nat.coprime_add_mul_right_left]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hw)

theorem same_class (hw : 0 < W) {x z : ℕ} (hx : m ∣ quotient a W x)
    (hz : m ∣ quotient a W z) : x ≡ z [MOD m] := by
  have hc := (quotient_coprime hw a x).of_dvd_left hx
  have hh := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hz).symm
  rw [quotient_eq hw,quotient_eq hw] at hh
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (Nat.ModEq.add_left_cancel' _ hh)

theorem Residues.dvd (hc : Residues S err) (he : 0 ≤ err)
    (hw : 0 < W) (a : ℕ) (hm : 0 < m) :
    ((S.filter (fun x => m ∣ quotient a W x)).card:ℝ) ≤
      (4*(2:ℝ)^m.primeFactors.card / m + err)*S.card := by
  by_cases h : ∃ x ∈ S, m ∣ quotient a W x
  · obtain ⟨z,_,hz⟩ := h
    refine le_trans ?_ (hc.estimate m z hm)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,same_class hw (mem_filter.mp hx).2 hz⟩
  · have heq : S.filter (fun x => m ∣ quotient a W x) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun x hx => h ⟨x,mem_filter.mp hx⟩
    rw [heq,card_empty,Nat.cast_zero]
    positivity

theorem pair_divisors (hn : 0 < n) (hy : 0 ≤ Y) (hs : (n:ℝ) ≤ Y^2) :
    tau n ≤ 2 * ((n.divisors.filter (fun d => d ≤ ⌊Y⌋₊)).card:ℝ) := by
  have h := card_filter_add_card_filter_not (s:=n.divisors) (fun d => d ≤ ⌊Y⌋₊)
  suffices hm : (n.divisors.filter (fun d => ¬d ≤ ⌊Y⌋₊)).card ≤
      (n.divisors.filter (fun d => d ≤ ⌊Y⌋₊)).card by
    unfold tau; exact_mod_cast (show n.divisors.card ≤
      2*(n.divisors.filter (fun d => d ≤ ⌊Y⌋₊)).card by omega)
  apply card_le_card_of_injOn (fun d => n/d)
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    have hd' := Nat.dvd_of_mem_divisors h1
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd',hn.ne'⟩,?_⟩
    have h3 : Y < (d:ℝ) := lt_of_not_ge fun h => h2 (Nat.le_floor h)
    have h4 : (↑(n/d):ℝ)*d = n := by exact_mod_cast Nat.div_mul_cancel hd'
    apply Nat.le_floor
    by_contra! ht
    nlinarith
  · intro d hd e he hde
    have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn.ne'
    have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp he).1) hn.ne'
    exact h1.symm.trans ((congrArg (n / ·) hde).trans h2)

theorem count_pair (h : ∀ x ∈ S, 0 < y x ∧ (y x:ℝ) ≤ Y^2) (hy : 0 ≤ Y) :
    ∑ x ∈ S, tau (y x) ≤ 2 * ∑ d ∈ possible S y Y,
      ((S.filter fun x => d ∣ y x).card:ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm (s:=possible S y Y),mul_sum]
  refine sum_le_sum fun x hx => ?_
  refine (pair_divisors (h x hx).1 hy (h x hx).2).trans ?_
  rw [sum_boole]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
  have h3 := Nat.dvd_of_mem_divisors h₁
  exact mem_filter.mpr ⟨(in_possible d).mpr
    ⟨⟨Nat.pos_of_dvd_of_pos h3 (h x hx).1,h₂⟩,x,hx,h3⟩,h3⟩

theorem Residues.mean (hc : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (h : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2) (hy : 0 ≤ Y) :
    ∑ x ∈ S, tau (quotient a W x) ≤
      (8 * (harmonic (possible S (quotient a W) Y))^2 + 2*Y*err) * S.card := by
  let s := possible S (quotient a W) Y
  have hs := possible_down S (quotient a W) Y
  have hcard : (s.card:ℝ) ≤ Y := by
    have hb := card_le_card (show s ⊆ Icc 1 ⌊Y⌋₊ from filter_subset _ _)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le hy)
  refine (count_pair h hy).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=s)
    (fun d hd => hc.dvd he hw a (hs d hd).1)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
  simp_rw [mul_div_assoc]
  rw [← mul_sum]
  have h1 := divisor_weight hs
  have h2 := mul_le_mul_of_nonneg_right hcard he
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  change (∑ d ∈ s, (2:ℝ)^d.primeFactors.card / d) ≤ (harmonic s)^2 at h1
  change _ ≤ (8*(harmonic s)^2+_)
  linarith

end
end E257.Sieve
end

/- DivisorBounds257 -/
section
namespace E257.Sieve
open Real Finset
noncomputable section
variable {T : ℝ} {a W N J j g : ℕ} {S : Finset ℕ}

/-- Bounds on one terminal value over the full unsieved interval. -/
def Bounded (S : Finset ℕ) (T : ℝ) (a W : ℕ) :=
  ∀ x ∈ S, 0 < val a W x ∧ (val a W x:ℝ) ≤ 3*exp T

theorem Bounded.quots (h : Bounded S T a W) :
    ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ (√(3*exp T))^2 := by
  intro x hx
  obtain ⟨h0,hx'⟩ := h x hx
  have h1 : 0 < quotient a W x := by
    rw [val_factor] at h0
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul h0.ne')
  rw [sq_sqrt (by positivity)]
  exact ⟨h1, (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hx'⟩

theorem root_bounds (ht : 1 ≤ T) :
    1 ≤ √(3*exp T) ∧ 1+log (√(3*exp T)) ≤ 4*T ∧
    √(3*exp T)*exp (-3*T/4) ≤ 2 := by
  have h1 : 1 ≤ exp T := Real.one_le_exp (zero_le_one.trans ht)
  have hy : 1 ≤ √(3*exp T) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 3*exp T by positivity)
  refine ⟨hy,?_,?_⟩
  · have hh : √(3*exp T) ≤ 3*exp T := by nlinarith
    have hlog := Real.log_le_log (zero_lt_one.trans_le hy) hh
    rw [Real.log_mul (by norm_num) (exp_pos _).ne',log_exp] at hlog
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  · have hh : √(3*exp T) ≤ 2*exp (T/2) := by
      have he : exp (T/2)^2 = exp T := by
        rw [sq,← Real.exp_add,add_halves]
      nlinarith [Real.exp_pos (T/2)]
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))

theorem unrestricted_mean (ht : 1 ≤ T) (hw : 0 < W)
    (h : Residues S (exp (-3*T/4))) (hs : Bounded S T a W) :
    ∑ x ∈ S, tau (quotient a W x) ≤ (132*T^2) * S.card := by
  obtain ⟨hy,hlog,he⟩ := root_bounds ht
  let s := possible S (quotient a W) (√(3*exp T))
  have hh : harmonic s ≤ 4*T := by
    refine le_trans ?_ ((harmonic_floor_upper _ hy).trans hlog)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  refine (h.mean (exp_pos _).le hw hs.quots (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change 8 * harmonic s ^ 2 + _ ≤ _
  nlinarith [pow_le_pow_left₀ (harm_nn s) hh 2]

/-- An exceptional prime of W in the primitive quotient must also divide
    the fixed gcd. -/
theorem quotient_prime (hw : 0 < W) {x p : ℕ} (hp : p.Prime) (hW : p ∣ W)
    (hd : p ∣ quotient a W x) : p ∣ Nat.gcd a W := by
  have h1 := (quotient_coprime hw a x).of_dvd_left hd
  have h2 : p ∣ Nat.gcd a W * (W/Nat.gcd a W) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hW
  exact (hp.dvd_mul.mp h2).resolve_right (hp.coprime_iff_not_dvd.mp h1)

def Avoids (S : Finset ℕ) (a W B : ℕ) (z : ℝ) :=
  ∀ x ∈ S, ∀ p : ℕ, p.Prime → B < p → (p:ℝ) ≤ z → ¬ p ∣ W → ¬ p ∣ val a W x

theorem Avoids.allow (hs : Avoids S a W (2*N*j) (Z T N J j)) (hw : 0 < W)
    {x p : ℕ} (hx : x ∈ S) (hp : p.Prime) (hd : p ∣ quotient a W x)
    (hl : 2*N*j < p) (hu : (p:ℝ) ≤ Z T N J j) : p ∣ Nat.gcd a W := by
  by_cases hW : p ∣ W
  · exact quotient_prime hw hp hW hd
  exact (hs x hx p hp hl hu hW (hd.trans (Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)))))).elim

theorem ratio_bound (ht : 1 ≤ T) (hn : 0 < N) (hj : 0 < j) (hj' : j ≤ J) :
    (1 + log (√(3*exp T)) + log (Z T N J j)) / log (Z T N J j) ≤
      1000000*(N:ℝ)*j^4 := by
  have hc := cut_pos (zero_lt_one.trans_le ht) hn (hj.trans_le hj') hj
  unfold Z
  rw [log_exp]
  apply (div_le_iff₀ hc).mpr
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hd : 1 ≤ 200000 * (N:ℝ) * (j:ℝ)^4 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h2)
  have h0 := zero_le_one.trans ht
  rw [cut,divisor_low hj']
  have he : 1000000*(N:ℝ)*(j:ℝ)^4 * (T/(200000*N*(j:ℝ)^4)) = 5*T := by
    field_simp
    ring
  rw [he]
  linarith [(root_bounds ht).2.1,div_le_self h0 hd]

def meanBound (N j : ℕ) : ℝ := 40000000000000 * (N:ℝ)^4 * (j:ℝ)^10

/-- Both sieved estimates, with g = gcd(a,W) in general, or g = 1 when
    each quotient is coprime to W. -/
theorem sharp_mean (ht : 1 ≤ T) (hw : 0 < W) (hn : 0 < N) (hj : 0 < j) (hj' : j ≤ J)
    (h : Residues S (exp (-3*T/4))) (hs : Bounded S T a W) (hg : 0 < g)
    (hallowed : ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ quotient a W x → 2*N*j < p →
      (p:ℝ) ≤ Z T N J j → p ∣ g) :
    ∑ x ∈ S, tau (quotient a W x) ≤ (meanBound N j * tau g ^ 2) * S.card := by
  let Y := √(3*exp T)
  let s := possible S (quotient a W) Y
  obtain ⟨hy,_,he⟩ := root_bounds ht
  have hz : 1 < Z T N J j :=
    Real.one_lt_exp_iff.mpr (cut_pos (zero_lt_one.trans_le ht) hn (hj.trans_le hj') hj)
  have hd : Down s := possible_down _ _ _
  have hsize : ∀ d ∈ s, (d:ℝ) ≤ Y := fun d h =>
    (Nat.cast_le.mpr ((in_possible _).mp h).1.2).trans (Nat.floor_le (by unfold Y; positivity))
  have hh : harmonic s ≤ 2000000*(N:ℝ)^2*(j:ℝ)^5*tau g := by
    have hb : 1 ≤ 2*N*j := Nat.mul_pos (Nat.mul_pos (by decide) hn) hj
    refine (rough_weight hd hb hg hy hz hsize ?_).trans ?_
    · intro d hd' p hp hp' hl hu
      obtain ⟨_,x,hx,hxd⟩ := (in_possible _).mp hd'
      exact hallowed x hx p hp (hp'.trans hxd) hl hu
    · have h1 := mul_le_mul_of_nonneg_left (ratio_bound ht hn hj hj')
        (show (0:ℝ) ≤ ↑(2*N*j) * tau g by unfold tau; positivity)
      exact h1.trans_eq (by push_cast; ring)
  refine (h.mean (exp_pos _).le hw hs.quots (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change 8*harmonic s^2 + _ ≤ _
  have h1 : 1 ≤ (N:ℝ)^4 * (j:ℝ)^10 * tau g^2 := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_)
      (one_le_pow₀ (tau_ge_one hg))
    · exact one_le_pow₀ (by exact_mod_cast hn)
    · exact one_le_pow₀ (by exact_mod_cast hj)
  unfold meanBound
  linarith [pow_le_pow_left₀ (harm_nn s) hh 2]
end
end E257.Sieve
end

/- ColumnRules257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section
variable {T : ℝ} {N J k p a W j x : ℕ}

def roots (a W p : ℕ) := (range p).filter fun r => p ∣ val a W r

theorem hit_root (h : p ∣ val a W x) (hp : 0 < p) : x%p ∈ roots a W p := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact (((Nat.mod_modEq x p).mul_left W).add_left a).trans (Nat.modEq_zero_iff_dvd.mpr h)

theorem roots_one (hp : Nat.Prime p) (hw : ¬ p ∣ W) (a : ℕ) :
    (roots a W p).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr t ht
  obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
  obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
  have he := (Nat.modEq_zero_iff_dvd.mpr hr2).trans (Nat.modEq_zero_iff_dvd.mpr ht2).symm
  have hm := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hw).gcd_eq_one
    (Nat.ModEq.add_left_cancel' a he)
  simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hr1),Nat.mod_eq_of_lt (mem_range.mp ht1)] using hm

/-- Depth j contributes N possible exclusions only when both cutoffs permit it. -/
def active (T : ℝ) (N J W p : ℕ) :=
  (Icc 1 J).filter (fun j => 2*N*j < p ∧ (p:ℝ) ≤ Z T N J j ∧ ¬p ∣ W)

def rules (T : ℝ) (N J W : ℕ) (A : Fin N → ℕ → ℕ) : Rules :=
  fun p => (active T N J W p).biUnion fun j =>
    univ.biUnion fun i => roots (A i j) W p

theorem active_size (ht : 0 < T) (hn : 0 < N) (hj : 0 < J)
    (hp : p ∈ pool T N J k) (W : ℕ) :
    (active T N J W p).card ≤ k ∧ 2*N*(active T N J W p).card ≤ p := by
  have hsub : active T N J W p ⊆ Icc 1 (min k (p/(2*N))) := by
    intro j h
    obtain ⟨h1,h2,h3,_⟩ := mem_filter.mp h
    obtain ⟨hl,_⟩ := mem_Icc.mp h1
    refine mem_Icc.mpr ⟨hl,le_min ?_ ?_⟩
    · by_contra! hgt
      have hz := Z_anti ht hn hj (Nat.succ_pos k) hgt
      exact not_lt_of_ge (h3.trans hz) (mem_pool.mp hp).2.1
    · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*N)).mpr
      rw [mul_comm]; exact h2.le
  have hb := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
  have hc := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*N)).mp
    (le_min_iff.mp hb).2
  exact ⟨(le_min_iff.mp hb).1,by rw [mul_comm]; exact hc⟩

theorem rules_admissible (ht : 0 < T) (hn : 0 < N) (hj : 0 < J)
    (W : ℕ) (A : Fin N → ℕ → ℕ) : Admiss T N J (rules T N J W A) := by
  intro k _ _ p hp
  let D := active T N J W p
  obtain ⟨hc,hhalf⟩ := active_size ht hn hj hp W
  have hcard : (rules T N J W A p).card ≤ N*D.card := by
    refine card_biUnion_le.trans ?_
    have he : (∑ _j ∈ D, N) = N*D.card := by simp [mul_comm]
    rw [← he]
    refine sum_le_sum fun j hm => card_biUnion_le.trans ?_
    have hh := (mem_filter.mp hm).2.2.2
    exact (sum_le_sum (s:=univ) (fun i _ => roots_one (mem_pool.mp hp).1 hh (A i j))).trans
      (by simp)
  refine ⟨?_,(Nat.mul_le_mul_right 2 hcard).trans ?_,hcard.trans (Nat.mul_le_mul_left N hc)⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hr).1
  · rw [mul_comm,← mul_assoc]
    exact hhalf

def sifted (T : ℝ) (N n W : ℕ) (A : Fin N → ℕ → ℕ) :=
  survivors n (rules T N (depth T) W A) (bands T N (depth T))

theorem column_avoids (ht : 1 < T) (hn : 0 < N) (n W : ℕ)
    (A : Fin N → ℕ → ℕ) (i : Fin N) (hj : 0 < j) (hj' : j ≤ depth T) :
    Avoids (sifted T N n W A) (A i j) W (2*N*j) (Z T N (depth T) j) := by
  intro x hx p hp hl hu hw hd
  have hz := Z_anti (zero_lt_one.trans ht) hn (depth_pos ht) (show 0 < 1 by decide) hj
  have hm := covered ht hn hp (hu.trans hz)
  refine (mem_filter.mp hx).2 p hm ?_
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hl,hu,hw⟩,
    mem_biUnion.mpr ⟨i,mem_univ _,hit_root hd hp.pos⟩⟩

theorem exact_prime (hp : Nat.Prime p) (hd : p ∣ quotient a W x)
    (hc : (quotient a W x).Coprime W) (hw : p ∣ Nat.gcd a W) : False :=
  hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) (hw.trans (Nat.gcd_dvd_right _ _))
end
end E257.Sieve
end

/- SieveLemma257 -/
section
namespace E257.Sieve
open Finset Real Filter
noncomputable section
variable {T ε : ℝ} {N n j W : ℕ} {A : Fin N → ℕ → ℕ} {S : Finset ℕ}

/-- Conclusions for the very same finite subset of the offsets 0,...,n−1.
    The bound on an individual form is only needed for its divisor estimate. -/
structure Column (S : Finset ℕ) (T : ℝ) (N n W : ℕ) (A : Fin N → ℕ → ℕ) : Prop where
  sub : S ⊆ range n
  classes : Residues S (exp (-3*T/4))
  excludes : ∀ i : Fin N, ∀ j, 0 < j → j ≤ depth T →
    Avoids S (A i j) W (2*N*j) (Z T N (depth T) j)
  mean : ∀ i : Fin N, ∀ j, Bounded S T (A i j) W →
    ∑ x ∈ S, tau (quotient (A i j) W x) ≤ 132*T^2 * S.card
  short : ∀ i : Fin N, ∀ j, 0 < j → j ≤ depth T → Bounded S T (A i j) W →
    ∑ x ∈ S, tau (quotient (A i j) W x) ≤
      (meanBound N j * tau (Nat.gcd (A i j) W)^2) * S.card
  exact_short : ∀ i : Fin N, ∀ j, 0 < j → j ≤ depth T → Bounded S T (A i j) W →
    (∀ x ∈ S, Nat.Coprime (quotient (A i j) W x) W) →
    ∑ x ∈ S, tau (quotient (A i j) W x) ≤ meanBound N j * S.card

theorem column_of_classes (ht : 1 < T) (hn : 0 < N) (hw : 0 < W)
    (h : Residues (sifted T N n W A) (exp (-3*T/4))) :
    Column (sifted T N n W A) T N n W A := by
  have he (i : Fin N) (j : ℕ) := column_avoids (j:=j) ht hn n W A i
  refine ⟨filter_subset _ _,h,he,fun i j hsize => unrestricted_mean ht.le hw h hsize,?_,?_⟩
  · intro i j hj hj' hsize
    exact sharp_mean ht.le hw hn hj hj' h hsize (Nat.gcd_pos_of_pos_right (A i j) hw)
      (fun _ hx p hp hd hl hu => (he i j hj hj').allow hw hx hp hd hl hu)
  · intro i j hj hj' hsize hcop
    have hm := sharp_mean ht.le hw hn hj hj' h hsize (g:=1) (by decide)
      (fun _ hx p hp hd hl hu => (exact_prime hp hd (hcop _ hx)
        ((he i j hj hj').allow hw hx hp hd hl hu)).elim)
    simpa [tau] using hm

/-- Direct finite form for the later construction, in log scale T. -/
theorem make_column (ht : 1 < T) (hn : 0 < N) (hw : 0 < W) (hroom : Room T N (depth T))
    (hlen : exp (98*T/100) ≤ n) (A : Fin N → ℕ → ℕ) :
    Column (sifted T N n W A) T N n W A :=
  column_of_classes ht hn hw <| (residue_sieve
    (rules_admissible (zero_lt_one.trans ht) hn (depth_pos ht) W A)
    hn (depth_pos ht) hroom hlen).2

/-- The uniform simultaneous sieve and divisor estimates for growing N.
    Translate the left endpoint into A. No primitivity assumption is made
    on A or W. The constant in meanBound is absolute. -/
theorem uniform_column (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ (N n W : ℕ) (A : Fin N → ℕ → ℕ),
      0 < N → (N:ℝ) ≤ (log P)^((1:ℝ)/10) → P^((98:ℝ)/100) ≤ (n:ℝ) → 0 < W →
      ∃ S : Finset ℕ, (n:ℝ)*P^(-ε) ≤ S.card ∧ Column S (log P) N n W A := by
  filter_upwards [uniform_sieve hε,tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (0:ℝ)] with P h ht hP
  intro N n W A hn hN hlen hw
  obtain ⟨hs,he⟩ := h N n _ hn hN hlen (rules_admissible
    (zero_lt_one.trans ht) hn (depth_pos ht) W A)
  rw [Real.rpow_def_of_pos hP,show log P * (-3 / 4) = -3 * log P / 4 by ring] at he
  exact ⟨_,hs,column_of_classes ht hn hw he⟩

/-- Specialization for choosing the common offset of a whole row of labels.
    The positive values of A i 1 are the labels at the first possible offset.
    The sizes of the labels themselves are unrestricted. -/
theorem rough_labels (ht : 1 < T) (hn : 0 < N) (hw : 0 < W)
    (hroom : Room T N (depth T)) (hlen : exp (98*T/100) ≤ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2*N → p ∣ W) (u : Fin N → ℕ)
    (hcop : ∀ i, (u i).Coprime W) :
    ∃ x < n, ∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ u i + W*x →
      exp (T/(200000*N)) < p := by
  let A : Fin N → ℕ → ℕ := fun i _ => u i
  have h := make_column ht hn hw hroom hlen A
  obtain ⟨x,hx⟩ := h.classes.nonempty
  refine ⟨x,mem_range.mp (h.sub hx),?_⟩
  intro i p hp hpd
  have hc : (u i + W*x).Coprime W := by
    rw [mul_comm W,Nat.coprime_add_mul_right_left]
    exact hcop i
  have hW := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpd)
  have hlarge : 2*N*1 < p := by
    rw [mul_one]; exact lt_of_not_ge fun hle => hW (hsmall p hp hle)
  by_contra! hle
  have hcut : (p:ℝ) ≤ Z T N (depth T) 1 := by
    simpa [Z,cut,divisor_low (show 1 ≤ depth T from depth_pos ht)] using hle
  exact h.excludes i 1 (by decide) (depth_pos ht) x hx p hp hlarge hcut hW hpd
end
end E257.Sieve
end

/- BadEvents257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical

def clean (B : Finset ℕ) (d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ∉ B

def rough (z : ℝ) (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → z < p

variable {S B : Finset ℕ} {a W N j : ℕ} {err Y T z : ℝ}

theorem sum_event {ι : Type*} {I : Finset ι} (f : ι → Finset ℕ) (w : ι → ℝ)
    (h : ∀ i ∈ I, ((f i).card:ℝ) ≤ w i * S.card) :
    ((I.biUnion f).card : ℝ) ≤ (∑ i ∈ I, w i) * S.card := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s:=I) (t:=f))

theorem square_sum (t M : ℕ) (ht : 0 < t) :
    ∑ i ∈ Ico t (t+M), (8:ℝ) / ((i:ℝ)+1)^2 ≤ (8:ℝ)/t := by
  let g (i : ℕ) : ℝ := -(8/(i:ℝ))
  have he := sum_Ico_sub g (Nat.le_add_right t M)
  refine le_trans (b:=∑ i ∈ Ico t (t+M), (g (i+1)-g i)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hp : (0:ℝ) < i := by exact_mod_cast ht.trans_le (mem_Ico.mp hi).1
    unfold g
    push_cast
    field_simp
    linarith
  · rw [he]
    unfold g
    linarith [show 0 ≤ 8 / (↑(t+M):ℝ) by positivity]

theorem nonsquare (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hs : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2)
    (hy : 0 ≤ Y) (hz : 1 ≤ z) (hr : ∀ x ∈ S, rough z (quotient a W x)) :
    ((S.filter fun x => ¬ Squarefree (quotient a W x)).card:ℝ) ≤
      (16/z + Y*err)*S.card := by
  let t := ⌊z⌋₊
  let M := ⌊Y⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr hz
  let I := Ico t (t+M)
  let f := fun i : ℕ => S.filter fun x => Nat.Prime (i+1) ∧ (i+1)^2 ∣ quotient a W x
  have hsub : (S.filter fun x => ¬ Squarefree (quotient a W x)) ⊆ I.biUnion f := by
    intro x hx
    obtain ⟨hx',hb⟩ := mem_filter.mp hx
    rw [Nat.squarefree_iff_prime_squarefree] at hb
    push Not at hb
    obtain ⟨p,hp,hp2⟩ := hb
    have hp' := hp
    have hp1 := hr x hx' p hp' ((dvd_mul_right _ _).trans hp2)
    have hp3 : t < p := by exact_mod_cast (Nat.floor_le (zero_le_one.trans hz)).trans_lt hp1
    have hp4 : p ≤ M := by
      have hlt : (p:ℝ)^2 ≤ Y^2 := le_trans (by
        rw [sq];exact_mod_cast Nat.le_of_dvd (hs x hx').1 hp2) (hs x hx').2
      exact Nat.le_floor (by nlinarith)
    apply mem_biUnion.mpr
    refine ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hx',?_⟩⟩
    rw [Nat.sub_add_cancel hp'.pos,sq]; exact ⟨hp',hp2⟩
  let w (i : ℕ) := 8/((i:ℝ)+1)^2+err
  have hf : ∀ i ∈ I, ((f i).card:ℝ) ≤ w i * S.card := by
    intro i _
    by_cases hp : Nat.Prime (i+1)
    · have hv := h.dvd he hw a (m:=(i+1)^2) (by positivity)
      unfold w f
      simpa [hp,Nat.primeFactors_prime_pow (show (2:ℕ) ≠ 0 by decide) hp,
        show (4:ℝ)*2=8 by norm_num] using hv
    · simp [f,hp]
      unfold w; positivity
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((sum_event f w hf).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : z ≤ 2*(t:ℝ) := by
    have h2 : (1:ℝ) ≤ t := by exact_mod_cast ht
    have h3 : z < (t:ℝ)+1 := Nat.lt_floor_add_one z
    linarith
  have h2 : (8:ℝ)/t ≤ 16/z := by
    rw [div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hz)]
    linarith
  unfold w I
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
  exact add_le_add ((square_sum t M ht).trans h2) (mul_le_mul_of_nonneg_right (Nat.floor_le hy) he)

theorem banned_event (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hz : 0 < z) (hr : ∀ x ∈ S, rough z (quotient a W x)) (B : Finset ℕ) :
    ((S.filter fun x => ∃ p ∈ B, Nat.Prime p ∧ p ∣ quotient a W x).card:ℝ)
      ≤ (B.card * (8/z+err))*S.card := by
  let f (p : ℕ) := S.filter fun x => p.Prime ∧ p ∣ quotient a W x
  have hsub : (S.filter fun x => ∃ p ∈ B, Nat.Prime p ∧ p ∣ quotient a W x) ⊆ B.biUnion f := by
    intro x hx
    obtain ⟨hx',p,hp,h1,h2⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx',h1,h2⟩⟩
  have hf : ∀ p ∈ B, ((f p).card:ℝ) ≤ (8/z+err) * S.card := by
    intro p _
    by_cases hn : (f p).Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨hx',hp,hp'⟩ := mem_filter.mp hx
      have hz' := hr x hx' p hp hp'
      have hv := h.dvd he hw a hp.pos
      rw [hp.primeFactors,card_singleton,pow_one,show (4:ℝ)*2=8 by norm_num] at hv
      simp only [f,hp,true_and]
      exact hv.trans (mul_le_mul_of_nonneg_right (add_le_add_left
        (div_le_div_of_nonneg_left (by norm_num) hz hz'.le) _) (by positivity))
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      positivity
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_event (I:=B) f (fun _ => 8/z+err) hf

def badCost (B : Finset ℕ) (z Y err : ℝ) := 16/z + Y*err + B.card*(8/z+err)

theorem bad_count (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hs : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2)
    (hy : 0 ≤ Y) (hz : 1 ≤ z) (hr : ∀ x ∈ S, rough z (quotient a W x)) (B : Finset ℕ) :
    ((S.filter fun x => ¬ clean B (quotient a W x)).card:ℝ) ≤ badCost B z Y err * S.card := by
  have hn := nonsquare h he hw hs hy hz hr
  have hb := banned_event h he hw (zero_lt_one.trans_le hz) hr B
  unfold badCost
  rw [add_mul]
  refine le_trans ?_ (add_le_add hn hb)
  rw [← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hx',hbad⟩ := mem_filter.mp hx
  by_cases hq : Squarefree (quotient a W x)
  · apply mem_union_right
    refine mem_filter.mpr ⟨hx',?_⟩
    by_contra hnone
    exact hbad ⟨hq,fun p hp hd hpb => hnone ⟨p,hpb,hp,hd⟩⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hx',hq⟩)
end
end E257.Sieve
end

/- GoodOffsets257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical
variable {S B : Finset ℕ} {a W N n j R : ℕ} {T z err : ℝ} {A : Fin N → ℕ → ℕ}

theorem Column.rough_at (hc : Column S T N n W A) (ht : 1 < T)
    (hn : 0 < N) (hw : 0 < W) (hr : R ≤ depth T)
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*N*R → p ∣ W)
    (i : Fin N) (hj : 0 < j) (hj' : j ≤ R) {x : ℕ} (hx : x ∈ S)
    (hq : Nat.Coprime (quotient (A i j) W x) W) :
    rough (Z T N (depth T) R) (quotient (A i j) W x) := by
  intro p hp hd
  have hpW := hp.coprime_iff_not_dvd.mp (hq.of_dvd_left hd)
  have hl : 2*N*j < p := lt_of_not_ge fun h => hpW
    (hs p hp (h.trans (Nat.mul_le_mul_left _ hj')))
  by_contra! hf
  have hle := hf.trans (Z_anti (zero_lt_one.trans ht) hn (depth_pos ht) hj hj')
  exact hpW (((hc.excludes i j hj (hj'.trans hr)).allow hw hx hp hd hl hle).trans
    (Nat.gcd_dvd_right _ _))

theorem keep_half {ι : Type*} (hs : Residues S err) (he : 0 ≤ err)
    (hw : 0 < W) (hz : 1 ≤ z) (I : Finset ι) (f : ι → ℕ)
    (hb : ∀ i ∈ I, Bounded S T (f i) W)
    (hr : ∀ i ∈ I, ∀ x ∈ S, rough z (quotient (f i) W x))
    (hcost : I.card * badCost B z (√(3*exp T)) err ≤ 1/2) :
    (S.card:ℝ)/2 ≤ ((S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) W x)).card:ℝ) := by
  let g (i : ι) := S.filter fun x => ¬clean B (quotient (f i) W x)
  have hf (i) (hi : i ∈ I) : ((g i).card:ℝ) ≤ badCost B z (√(3*exp T)) err * S.card :=
    bad_count hs he hw (hb i hi).quots (by positivity) hz (hr i hi) B
  have h := sum_event g (fun _ => badCost B z (√(3*exp T)) err) hf
  rw [sum_const,nsmul_eq_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg S.card))
  let G := S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) W x)
  have hsub : S ⊆ G ∪ I.biUnion g := by
    intro x hx
    by_cases hgood : ∀ i ∈ I, clean B (quotient (f i) W x)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hgood⟩)
    push Not at hgood
    obtain ⟨i,hi,hbad⟩ := hgood
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hbad⟩⟩)
  have hsum : (S.card:ℝ) ≤ G.card + (I.biUnion g).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change _ ≤ (G.card:ℝ)
  linarith

theorem rough_length {q : ℕ} (hq : q ≠ 0) (hr : rough (exp z) q) :
    q.primeFactorsList.length * z ≤ log (q : ℝ) := by
  apply (Real.exp_le_exp).mp
  rw [exp_log (by positivity), exp_nat_mul]
  have h : ∀ (l : List ℕ), (∀ p ∈ l, exp z ≤ p) → exp z ^ l.length ≤ (l.prod:ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hp
      rw [List.length_cons,List.prod_cons,Nat.cast_mul,pow_succ']
      exact mul_le_mul (hp p (by simp)) (ih fun r hr' => hp r (by simp [hr'])) (by positivity)
        (by positivity)
  simpa only [Nat.prod_primeFactorsList hq] using h q.primeFactorsList
    (fun p hp => (hr p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)).le)
end
end E257.Sieve
end

/- LabelSieve257 -/
section
namespace E257.CRT
open Finset Real
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] {Δ P N A C : ℕ}

def label (Δ C : ℕ) (u : ℤ) := 1+Δ*(C+u.toNat)
def cutoff (P N : ℕ) := exp (log P/(200000*N))

theorem label_cop (Δ C : ℕ) (u : ℤ) : Nat.Coprime (label Δ C u) Δ := by
  rw [label,mul_comm Δ,Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

theorem label_int (Δ C : ℕ) {u : ℤ} (hu : 0 ≤ u) :
    (label Δ C u:ℤ) = 1+(Δ:ℤ)*(C+u) := by simp [label,Int.toNat_of_nonneg hu]

theorem choose_offset (u : ι → ℤ) (hn : 0 < Fintype.card ι) (hΔ : 0 < Δ)
    (ht : 1 < log P) (hr : Sieve.Room (log P) (Fintype.card ι) (Sieve.depth (log P)))
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*Fintype.card ι → p ∣ Δ) :
    ∃ C ∈ Ico P (2*P), ∀ i, Sieve.rough (cutoff P (Fintype.card ι)) (label Δ C (u i)) := by
  let e := Fintype.equivFin ι
  let a := fun i => label Δ P (u (e.symm i))
  have hp : 0 < P := Nat.pos_of_ne_zero (by intro he; norm_num [he] at ht)
  have hlen : exp (98*log P/100) ≤ P := by
    have h1 : exp (98*log P/100) ≤ exp (log P) := exp_le_exp.mpr (by linarith)
    rwa [exp_log (by positivity)] at h1
  obtain ⟨x,hx,h⟩ := Sieve.rough_labels ht hn hΔ hr hlen hs a (fun _ => label_cop _ _ _)
  refine ⟨P+x,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  intro i p hpr hd
  apply h (e i) p hpr
  rw [show a (e i)+Δ*x = label Δ (P+x) (u i) by simp only [a,e.symm_apply_apply,label]; ring]
  exact hd

theorem label_omega {d : ℕ} (hn : 0 < N) (ht : 1 < log P)
    (hp : 0 < d) (hd : d ≤ P^2) (hr : Sieve.rough (cutoff P N) d) :
    d.primeFactorsList.length ≤ 400000*N := by
  have h1 := Sieve.rough_length hp.ne' hr
  have h2 := log_le_log (by positivity : (0:ℝ) < d) (show (d:ℝ) ≤ P^2 by exact_mod_cast hd)
  rw [log_pow] at h2
  have h3 := h1.trans h2
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h3
  have h4 : (d.primeFactorsList.length:ℝ) ≤ 400000*N := by
    apply le_of_mul_le_mul_right _ (show 0 < log P by linarith)
    push_cast at h3
    linarith
  exact_mod_cast h4

structure Bank (u : ι → ℤ) (Δ P C A : ℕ) : Prop where
  range : C ∈ Ico P (2*P)
  nonneg : ∀ i, 0 ≤ u i
  coprime : ∀ i j, i ≠ j → Nat.Coprime (label Δ C (u i)) (label Δ C (u j))
  lower : ∀ i, 1 < label Δ C (u i)
  upper : ∀ i, label Δ C (u i) ≤ P^2
  primes : ∀ i, Stage.Rough (A^11) (label Δ C (u i))
  length : ∀ i, (label Δ C (u i)).primeFactorsList.length ≤ 400000*Fintype.card ι

theorem bank_exists (u : ι → ℤ) (hn : 0 < Fintype.card ι) (hΔ : 0 < Δ) (hA : 2 ≤ A)
    (hΔ' : 4*Δ ≤ P) (hc : (A:ℝ)^11 ≤ cutoff P (Fintype.card ι))
    (ha : A^11 ≤ P) (ht : 1 < log P)
    (hr : Sieve.Room (log P) (Fintype.card ι) (Sieve.depth (log P)))
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*Fintype.card ι → p ∣ Δ)
    (hu : ∀ i, 0 ≤ u i ∧ (u i).natAbs ≤ A^6) (hi : Function.Injective u) :
    ∃ C, Bank u Δ P C A := by
  obtain ⟨C,hC,hrough⟩ := choose_offset u hn hΔ ht hr hs
  obtain ⟨hlo,hup⟩ := mem_Ico.mp hC
  have hp : 0 < P := by omega
  have primes (i) : Stage.Rough (A^11) (label Δ C (u i)) := by
    intro p hpr hd
    exact_mod_cast hc.trans_lt (hrough i p hpr hd)
  have lower (i) : 1 < label Δ C (u i) :=
    Nat.lt_add_of_pos_right (Nat.mul_pos hΔ (Nat.add_pos_left (hp.trans_le hlo) _))
  have upper (i) : label Δ C (u i) ≤ P^2 := by
    have h1 : (u i).toNat ≤ P := (show (u i).toNat ≤ (u i).natAbs by omega).trans
      ((hu i).2.trans ((Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 6 ≤ 11)).trans ha))
    unfold label
    have h2 := Nat.mul_le_mul hΔ' (show C+(u i).toNat ≤ 3*P by omega)
    nlinarith
  refine ⟨C,hC,fun i => (hu i).1,?_,lower,upper,primes,
    fun i => label_omega hn ht (Nat.zero_lt_of_lt (lower i)) (upper i) (hrough i)⟩
  intro i j hij
  have hne : u j-u i ≠ 0 := sub_ne_zero.mpr (hi.ne hij.symm)
  have hsize : (u j-u i).natAbs ≤ A^11 := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    have h2 := Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 7 ≤ 11)
    refine le_trans ?_ h2
    rw [pow_succ]
    nlinarith [(hu i).2,(hu j).2,Nat.mul_le_mul_left (A^6) hA]
  apply Stage.disjoint_labels (primes i) (label_cop _ _ _) hne hsize
  rw [label_int _ _ (hu i).1,label_int _ _ (hu j).1]
  ring
end
end E257.CRT
end

/- StageScale257 -/
section
namespace E257.Box
open Real Finset
open scoped Classical
noncomputable section
variable {A s n Δ C : ℕ}

def charge (s n : ℕ) := 100000000*n*2^(s+1)
def heightAt (A s n : ℕ) := A^charge s n
def enlarge (A s n : ℕ) := (heightAt A s n)^(20*(n+1))

theorem charge_le (hn : 0 < n) (s : ℕ) :
    11 ≤ charge s n ∧ 2^(s+1)+1 ≤ charge s n ∧ 2200000*n ≤ charge s n := by
  unfold charge
  have h : 1 ≤ (2:ℕ)^(s+1) := Nat.one_le_pow _ _ (by decide)
  have h1 := Nat.mul_le_mul_left (100000000*n) h
  have h2 := Nat.mul_le_mul_right (2^(s+1)) (Nat.mul_le_mul_left 100000000 hn)
  omega

theorem height_lb (hA : 2 ≤ A) (hn : 0 < n) (s : ℕ) :
    A^11 ≤ heightAt A s n ∧ 4*A ≤ heightAt A s n := by
  have h1 : A^11 ≤ heightAt A s n :=
    Nat.pow_le_pow_right (by omega) (charge_le hn s).1
  refine ⟨h1,le_trans ?_ h1⟩
  have h2 : 4 ≤ A^2 := by nlinarith
  exact (Nat.mul_le_mul_right A h2).trans (Nat.pow_le_pow_right (by omega)
    (show 2+1 ≤ 11 by decide))

theorem cutoff_lb (hA : 2 ≤ A) (hn : 0 < n) (s : ℕ) :
    (A:ℝ)^11 ≤ CRT.cutoff (heightAt A s n) n := by
  have ha : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have ha' : (0:ℝ) < A := by linarith
  rw [CRT.cutoff,← log_le_iff_le_exp (by positivity),log_pow,heightAt,Nat.cast_pow,log_pow,
    le_div_iff₀ (by positivity)]
  have h1 : (2200000:ℝ)*n ≤ charge s n := by exact_mod_cast (charge_le hn s).2.2
  push_cast
  linarith [mul_le_mul_of_nonneg_right h1 (log_nonneg ha)]

theorem stage_growth (hA : 2 ≤ A) (hn : 0 < n)
    (hd : 1 ≤ Δ) (hd' : Δ ≤ A) (hC : C ∈ Ico (heightAt A s n) (2*heightAt A s n)) :
    let α := 1+Δ*C
    A ≤ enlarge A s n ∧ Δ*A^11 < α ∧
      Δ*(A*A^(2^(s+1))) ≤ α ∧ α*A ≤ enlarge A s n := by
  let P := heightAt A s n
  obtain ⟨hc,hc'⟩ := mem_Ico.mp hC
  obtain ⟨hp,hp'⟩ := height_lb hA hn s
  have ha : A ≤ P := by unfold P; omega
  have hb : 1 ≤ P := by omega
  have h1 : P^4 ≤ enlarge A s n := Nat.pow_le_pow_right hb (show 4 ≤ 20*(n+1) by omega)
  have h2 : A ≤ enlarge A s n :=
    (ha.trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)).trans h1
  have h3 : Δ*A^11 < 1+Δ*C := by
    have := Nat.mul_le_mul_left Δ (hp.trans hc)
    omega
  have h4 := SmallRadix.offset_gap (D:=Δ) le_rfl (show 1 ≤ A by omega)
    (charge_le hn s).2.1 hc
  refine ⟨h2,h3,h4,le_trans ?_ h1⟩
  have h5 : 1+Δ*C ≤ P^2 := by
    have h6 : 4*Δ ≤ P := (Nat.mul_le_mul_left _ hd').trans hp'
    have h7 := Nat.mul_le_mul h6 hc'.le
    change 4*Δ*C ≤ P*(2*P) at h7
    nlinarith [show 2 ≤ P by omega]
  have h8 : A ≤ P^2 := ha.trans (Nat.le_self_pow (by decide) _)
  rw [show (4:ℕ) = 2+2 from rfl,pow_add]
  exact Nat.mul_le_mul h5 h8

theorem enlarge_modulus {ι : Type*} [Fintype ι] (hA : 2 ≤ A)
    (hn : 0 < Fintype.card ι) (hd : Δ ≤ A)
    {u : ι → ℤ} (bank : CRT.Bank u Δ (heightAt A s (Fintype.card ι)) C A) :
    Δ * ∏ i, CRT.label Δ C (u i)^2 ≤ enlarge A s (Fintype.card ι) := by
  let P := heightAt A s (Fintype.card ι)
  have h1 : A ≤ P := le_trans (by omega : A ≤ 4*A) (height_lb hA hn s).2
  calc
    _ ≤ P * ∏ _i : ι, (P^2)^2 := Nat.mul_le_mul (hd.trans h1)
      (prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => Nat.pow_le_pow_left (bank.upper i) 2)
    _ = P^(4*Fintype.card ι+1) := by
      rw [prod_const,card_univ,← pow_mul,← pow_mul,pow_succ']
      rw [← mul_assoc]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (show 4*Fintype.card ι+1 ≤ 20*(Fintype.card ι+1) by omega)
end
end E257.Box
end

/- ChooseStage257 -/
section
namespace E257.Box
open Real Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C : ℕ}

abbrev Pick (S : Finset ℕ) (K m : ℕ) := ↥(strings ↥S K m)
def number (S : Finset ℕ) (K m : ℕ) := Fintype.card (Pick S K m)
def U' (B : ℕ) (w : Pick S K m) := U K m B (gen S) w.val
def V' (B : ℕ) (w : Pick S K m) := V K m B (gen S) w.val
def slope (B Δ C : ℕ) (w : Pick S K m) := CRT.label Δ C (U' B w)
def shift (B Δ C : ℕ) (w : Pick S K m) (x : ℤ) :=
  (slope B Δ C w:ℤ)*x - Δ*V' B w
def modulus (S : Finset ℕ) (K m B Δ C : ℕ) :=
  Δ * ∏ w : Pick S K m, slope B Δ C w ^ 2
def offset (Δ C : ℕ) := 1+Δ*C

theorem number_pos (S : Finset ℕ) (K m : ℕ) : 0 < number S K m := by
  rw [number,Fintype.card_coe]
  exact lt_of_lt_of_le (by positivity) (strings_count _ _ _).1

theorem shift_eq (h : Sized S K H m R A B Λ) (w : Pick S K m)
    (Δ C : ℕ) (x : ℤ) :
    shift B Δ C w x = output S K m B (offset Δ C) Δ x w.val := by
  rw [shift,slope,U',CRT.label_int _ _ (h.U_bound w.property).1]
  unfold V' output offset proj
  push_cast
  ring

structure Selected (S : Finset ℕ) (K H m R A B Λ s k Δ C : ℕ) : Prop where
  frame : Frame s Λ k A B S
  sized : Sized S K H m R A B Λ
  index : k < s
  Kmin : 2 ≤ K
  pos : 1 ≤ Δ
  old : Δ ≤ A
  bank : CRT.Bank (fun w : Pick S K m => U' B w) Δ (heightAt A s (number S K m)) C A

theorem choose_stage (h : Sized S K H m R A B Λ) (f : Frame s Λ k A B S)
    (hk : k < s) (hK : 2 ≤ K) (hd : 1 ≤ Δ) (hd' : Δ ≤ A)
    (ht : 1 < log (heightAt A s (number S K m)))
    (hr : Sieve.Room (log (heightAt A s (number S K m))) (number S K m)
      (Sieve.depth (log (heightAt A s (number S K m)))))
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*number S K m → p ∣ Δ) :
    ∃ C, Selected S K H m R A B Λ s k Δ C := by
  have hn := number_pos S K m
  obtain ⟨ha,hb⟩ := height_lb h.large2 hn s
  have hu (w : Pick S K m) := h.U_bound w.property
  have hi : Function.Injective (fun w : Pick S K m => U' B w) := by
    intro i j hij
    exact Subtype.ext (distinct_U h.basis h.room.gap i.property j.property hij)
  obtain ⟨C,hc⟩ := CRT.bank_exists _ hn hd h.large2 ((Nat.mul_le_mul_left _ hd').trans hb)
    (cutoff_lb h.large2 hn s) ha ht hr hs (fun w => ⟨(hu w).1,(hu w).2.abs⟩) hi
  exact ⟨C,f,h,hk,hK,hd,hd',hc⟩

variable (h : Selected S K H m R A B Λ s k Δ C)
include h

theorem Selected.growth :
    let A' := enlarge A s (number S K m)
    A ≤ A' ∧ Δ*A^11 < offset Δ C ∧
      Frame s Λ (k+1) A' (offset Δ C * B) (advance S B (offset Δ C) Δ) ∧
      modulus S K m B Δ C ≤ A' := by
  have hn := number_pos S K m
  obtain ⟨ha,hα,ht,hb⟩ := stage_growth h.sized.large2 hn h.pos h.old h.bank.range
  have h1 := (Nat.mul_le_mul_left Δ (Nat.mul_le_mul_right (A^(2^(s+1)))
    h.sized.coeff)).trans ht
  exact ⟨ha,hα,h.frame.next ha h.pos (h.old.trans ha) h1
    ((Nat.mul_le_mul_left _ h.sized.top).trans hb),enlarge_modulus h.sized.large2 hn h.old h.bank⟩

theorem Selected.next {f : ℕ → ℤ} (hr : Ready S K B R f) (w : Pick S K m) :
    Ready (advance S B (offset Δ C) Δ) K (offset Δ C*B)
      (nextRadius K m (Fintype.card ↥S) R) (fun j => shift B Δ C w (f j)) := by
  simp_rw [shift_eq h.sized]
  exact hr.next (by nlinarith [h.sized.room.width]) _ _ w.property

theorem Selected.early {f : ℕ → ℤ} (hr : Ready S K B R f)
    (hj : 1 ≤ j) (hj' : j ≤ K) :
    (K+1)^8 * (univ.image (fun w : Pick S K m => shift B Δ C w (f j))).card ≤ number S K m := by
  have hsub : (univ.image (fun w : Pick S K m => shift B Δ C w (f j))) ⊆
      (strings ↥S K m).image (output S K m B (offset Δ C) Δ (f j)) := by
    apply image_subset_iff.mpr
    exact fun w _ => mem_image.mpr ⟨w.val,w.property,(shift_eq h.sized w _ _ _).symm⟩
  rw [number,Fintype.card_coe]
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
    (hr.early_card h.sized.room hj hj' _ _)

theorem Selected.distinct {f f' : ℕ → ℤ} (hr : Ready S K B R f) (hr' : Ready S K B R f')
    (hj : K+1 ≤ j) (hj' : j ≤ H) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ H)
    {w w' : Pick S K m} (he : shift B Δ C w (f j) = shift B Δ C w' (f' i)) :
    f j = f' i ∧ w = w' := by
  rw [shift_eq h.sized,shift_eq h.sized] at he
  have he' := h.sized.no_cross h.Kmin w.property w'.property hr hr' (by omega : 1 ≤ j)
    hj' hi hi' h.growth.2.1 he
  rw [← he'] at he
  exact ⟨he',Subtype.ext (hr.separate h.Kmin h.frame h.index.le h.sized.room hj hj' _
    h.pos w.property w'.property he)⟩
end
end E257.Box
end

/- Spare257 -/
section
namespace E257.CRT
open Finset
variable {y W V g h d p D a e k n j : ℕ}

/-- One unused factor of each prime of the modulus. -/
def Spare (W g : ℕ) := ∀ p : ℕ, p.Prime → p ∣ W → g*p ∣ W

theorem Spare.coprime (hs : Spare W (Nat.gcd y W)) (hw : 0 < W) :
    Nat.Coprime (y / Nat.gcd y W) W := by
  apply Nat.coprime_of_dvd
  intro p hp hd hW
  have h := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right y hw)
  exact hp.coprime_iff_not_dvd.mp (h.of_dvd_left hd)
    (Nat.dvd_div_of_mul_dvd (hs p hp hW))

theorem Spare.mul (ha : Spare W g) (hb : Spare V h) (hg : g ∣ W) (hh : h ∣ V) :
    Spare (W*V) (g*h) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h1|h2
  · rw [mul_right_comm]; exact Nat.mul_dvd_mul (ha p hp h1) hh
  · rw [mul_assoc]; exact Nat.mul_dvd_mul hg (hb p hp h2)

theorem Spare.square (d : ℕ) : Spare (d^2) d := by
  intro p hp hd
  rw [sq]
  exact Nat.mul_dvd_mul_left _ (hp.dvd_of_dvd_pow hd)

theorem Spare.one (W : ℕ) : Spare W 1 := by
  intro p _ hd; simpa using hd

theorem Spare.power (hg : g ∣ W^D) (h : g < 2^D) (hw : 0 < W) :
    Spare (W^D) g := by
  intro p hp hd
  apply (Nat.dvd_div_iff_mul_dvd hg).mp
  by_contra hno
  have hc := (hp.coprime_iff_not_dvd.mpr hno).pow_left D
  have hpw : p^D ∣ g * (W^D / g) := by
    rw [Nat.mul_div_cancel' hg]
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) D
  have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg (pow_pos hw D))
    (hc.dvd_of_dvd_mul_right hpw)
  exact h.not_ge ((Nat.pow_le_pow_left hp.two_le D).trans hle)

theorem offset (hw : 0 < W) (a k : ℕ) : ∃ n, n+k ≡ a [MOD W] := by
  refine ⟨a+(W-1)*k,?_⟩
  rw [add_assoc,← Nat.succ_mul, show (W-1).succ = W by omega]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right W k)).add_left a |>.trans (by rw [add_zero])

theorem solve (hw : 0 < W) (he : Nat.Coprime W e) (a k : ℕ) :
    ∃ n, e*(n+k) ≡ a [MOD W] := by
  obtain ⟨x,hx,he'⟩ := Nat.chineseRemainder he a 0
  obtain ⟨d,rfl⟩ := Nat.modEq_zero_iff_dvd.mp he'
  obtain ⟨n,hn⟩ := offset hw d k
  exact ⟨n,(hn.mul_left _).trans hx⟩

theorem gcd_control (ha : 0 < a) (he : a < e) (h : e*(n+k) ≡ a [MOD W]) (j : ℕ) :
    Nat.gcd (n+j) W ≤ a + e*(k+j) := by
  let g := Nat.gcd (n+j) W
  have h1 : e*(n+k) ≡ a [MOD g] := h.of_dvd (Nat.gcd_dvd_right _ _)
  have h2 : e*(n+j) ≡ 0 [MOD g] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _))
  have h3 : e*k ≡ a+e*j [MOD g] := by
    have h4 := (h2.add_right (e*k)).symm.trans (show e*(n+j)+e*k ≡ a+e*j [MOD g] by
      rw [show e*(n+j)+e*k = e*(n+k)+e*j by ring]
      exact h1.add_right _)
    rwa [zero_add] at h4
  have hne : a+e*j ≠ e*k := by
    intro heq
    have hd : e ∣ a + e*j := heq.symm ▸ dvd_mul_right _ _
    exact he.not_ge (Nat.le_of_dvd ha ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hd))
  have hd := Int.natAbs_dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp h3)
  have hp : 0 < ((↑(a+e*j):ℤ)-↑(e*k)).natAbs := by omega
  have hle : g ≤ ((↑(a+e*j):ℤ)-↑(e*k)).natAbs := Nat.le_of_dvd hp hd
  change g ≤ _
  rw [mul_add]
  omega
end E257.CRT
end

/- CRTClass257 -/
section
namespace E257.CRT
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {W V n r y : ℕ} {f : ι → ℕ} {x : ℤ}

def At (r W : ℕ) (y : ℕ) (x : ℤ) := (y:ℤ) ≡ r + x [ZMOD (W:ℤ)]

theorem At.of_dvd (h : At r W y x) (hv : V ∣ W) : At r V y x :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hv) h

theorem At.change {r' : ℕ} {x' : ℤ} (h : At r W y x) (hr : r ≡ r' [MOD W])
    (hx : x ≡ x' [ZMOD (W:ℤ)]) : At r' W y x' :=
  Int.ModEq.trans h ((Int.natCast_modEq_iff.mpr hr).add hx)

theorem At.same {y' : ℕ} (h : At r W y x) (h' : At r W y' x) :
    Nat.gcd y W = Nat.gcd y' W :=
  (Int.natCast_modEq_iff.mp (Int.ModEq.trans h (Int.ModEq.symm h'))).gcd_eq

theorem representative (hw : 0 < W) (x : ℤ) :
    ∃ a : ℕ, (a:ℤ) ≡ x [ZMOD (W:ℤ)] := by
  refine ⟨(x%(W:ℤ)).toNat,?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.emod_emod _ _

theorem At.exists (hw : 0 < W) (r : ℕ) (x : ℤ) : ∃ y, At r W y x :=
  representative hw _

theorem two_classes (h : Nat.Coprime W V) (hv : 0 < V) (r : ℕ) (x : ℤ) :
    ∃ a : ℕ, a ≡ r [MOD W] ∧ (a:ℤ) ≡ x [ZMOD (V:ℤ)] := by
  obtain ⟨b,hb⟩ := representative hv x
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder h r b
  exact ⟨a,ha,(Int.natCast_modEq_iff.mpr ha').trans hb⟩

def Pair (f : ι → ℕ) := ∀ i j, i ≠ j → Nat.Coprime (f i) (f j)

theorem many_classes (hp : ∀ i, 0 < f i) (hc : Pair f)
    (hw : ∀ i, Nat.Coprime W (f i)) (r : ℕ) (c : ι → ℤ) :
    ∃ a : ℕ, a ≡ r [MOD W] ∧ ∀ i, (a:ℤ) ≡ c i [ZMOD (f i:ℤ)] := by
  choose b hb using fun i => representative (hp i) (c i)
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset b f univ (fun i _ => (hp i).ne')
    (fun i _ j _ => hc i j)
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder
    (Nat.Coprime.prod_right (s:=f) (t:=univ) (fun i _ => hw i)) r m
  refine ⟨a,ha,fun i => ?_⟩
  have h1 := (ha'.of_dvd (dvd_prod_of_mem f (mem_univ i))).trans (hm i (mem_univ i))
  exact (Int.natCast_modEq_iff.mpr h1).trans (hb i)

omit [Fintype ι]
theorem Pair.pow (h : Pair f) (n : ℕ) : Pair (fun i => f i^n) :=
  fun i j hij => ((h i j hij).pow_left n).pow_right n

theorem Pair.gcd_prod (h : Pair f) (y : ℕ) (s : Finset ι) :
    Nat.gcd y (∏ i ∈ s, f i) = ∏ i ∈ s, Nat.gcd y (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => h i j (by rintro rfl; contradiction)
    rw [prod_insert hi,prod_insert hi,hc.gcd_mul,ih]

theorem Pair.spare_prod (h : Pair f) (y : ℕ) (s : Finset ι)
    (hs : ∀ i, Spare (f i) (Nat.gcd y (f i))) :
    Spare (∏ i ∈ s, f i) (Nat.gcd y (∏ i ∈ s, f i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,Nat.gcd_one_right]; exact Spare.one _
  | @insert i s hi ih =>
    have hc : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => h i j (by rintro rfl; contradiction)
    rw [prod_insert hi,hc.gcd_mul]
    exact (hs i).mul ih (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

theorem square_exact {q : ℤ} (he : (y:ℤ) = (n:ℤ)*q) (hc : n.Coprime q.natAbs) :
    Nat.gcd y (n^2) = n := by
  have h : y = n*q.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs he
  rw [h,sq,Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]

theorem square_absent (hc : n.Coprime y) : Nat.gcd y (n^2) = 1 :=
  (hc.symm.pow_right 2).gcd_eq_one
end
end E257.CRT
end

/- StageClass257 -/
section
namespace E257.Box
open Finset CRT
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C y r r' : ℕ}

def factor (B Δ C : ℕ) (w : Pick S K m) := slope B Δ C w ^ 2
def added (S : Finset ℕ) (K m B Δ C : ℕ) := ∏ w : Pick S K m, factor B Δ C w
def Classes (S : Finset ℕ) (K m B Δ C r r' : ℕ) :=
  r' ≡ r [MOD Δ] ∧ ∀ w : Pick S K m, (r':ℤ) ≡ (Δ:ℤ)*V' B w [ZMOD (factor B Δ C w:ℤ)]

theorem old_cop (S : Finset ℕ) (K m B Δ C : ℕ) : Nat.Coprime Δ (added S K m B Δ C) :=
  Nat.Coprime.prod_right fun _ _ => ((label_cop _ _ _).symm.pow_right 2)

theorem shift_preserves (w : Pick S K m) (B Δ C : ℕ) (x : ℤ) :
    shift B Δ C w x ≡ x [ZMOD (Δ:ℤ)] := by
  rw [Int.modEq_iff_dvd,shift,slope,label]
  push_cast
  exact ⟨V' B w - (C+((U' B w).toNat:ℤ))*x,by ring⟩

theorem Classes.previous (hc : Classes S K m B Δ C r r') {w : Pick S K m} {x : ℤ}
    (hy : At r' (modulus S K m B Δ C) y (shift B Δ C w x)) : At r Δ y x :=
  (hy.of_dvd (dvd_mul_right Δ _)).change hc.1 (shift_preserves _ _ _ _ _)

variable (h : Selected S K H m R A B Λ s k Δ C)
include h

theorem Selected.pair : Pair (@factor S K m B Δ C) :=
  Pair.pow (f:=@slope S K m B Δ C) h.bank.coprime 2

theorem Selected.classes (r : ℕ) : ∃ r', Classes S K m B Δ C r r' :=
  many_classes (f:=@factor S K m B Δ C) (fun i => pow_pos (Nat.zero_lt_of_lt (h.bank.lower i)) 2)
    h.pair (fun _ => ((label_cop _ _ _).symm.pow_right 2)) r (fun w => Δ*V' B w)

theorem Selected.gcd_one_label (hc : Classes S K m B Δ C r r')
    {f : ℕ → ℤ} (hr : Ready S K B R f) (hj : 1 ≤ j) (hj' : j ≤ H)
    {w : Pick S K m} (hy : At r' (modulus S K m B Δ C) y (shift B Δ C w (f j)))
    (v : Pick S K m) :
    let g := Nat.gcd y (factor B Δ C v)
    (g = slope B Δ C v ∧ shift B Δ C w (f j) = shift B Δ C v (f j)) ∨
    (g = 1 ∧ shift B Δ C w (f j) ≠ shift B Δ C v (f j)) := by
  let n : ℤ := y - shift B Δ C w (f j)
  have hd : factor B Δ C v ∣ modulus S K m B Δ C :=
    (dvd_prod_of_mem _ (mem_univ v)).trans (dvd_mul_left _ _)
  have hn : (slope B Δ C v:ℤ)^2 ∣ n - Δ*V' B v := by
    have h1 := hy.of_dvd hd
    unfold At at h1
    have h2 : n ≡ r' [ZMOD (factor B Δ C v:ℤ)] :=
      (h1.sub (Int.ModEq.refl (shift B Δ C w (f j)))).trans (by rw [add_sub_cancel_right])
    have h3 := Int.modEq_iff_dvd.mp ((h2.trans (hc.2 v)).symm)
    simpa only [factor,Nat.cast_pow] using h3
  have hb := h.sized.basis.high
  have h1 := hr.close h.Kmin h.sized.basis h.sized.room hj hj'
  have hnz : f j ≠ 0 := by
    have hh : (B:ℤ) ≤ j*(B:ℤ) := le_mul_of_one_le_left hb.le (by omega)
    have := (abs_le.mp (le_refl |f j-j*(B:ℤ)|)).1
    omega
  have hh := (h.sized.shift h.Kmin hr hj hj').mono
    (by have := h.sized.large2; omega) (by decide : 3 ≤ 11)
  let t := proj K m B (f j) (gen S) w.val - proj K m B (f j) (gen S) v.val
  have hsub : t.natAbs ≤ A^11 :=
    (h.sized.proj_bound w.property h.Kmin hr hj hj').diff
      (h.sized.proj_bound v.property h.Kmin hr hj hj') h.sized.large2
  have he : shift B Δ C w (f j) - shift B Δ C v (f j) = Δ*t := by
    rw [shift_eq h.sized,shift_eq h.sized]; unfold output t; ring
  have he' : (y:ℤ) = n + ((slope B Δ C v:ℤ)*f j - Δ*V' B v) + Δ*t := by
    change (y:ℤ) = n + shift B Δ C v (f j) + Δ*t
    unfold n; linarith
  rcases Stage.competitor (d:=slope B Δ C v) (Δ:=Δ) (h.bank.primes v)
      (label_cop _ _ _) hnz hh.abs hn he' hsub with ⟨ht,q,hq,hcop⟩|⟨ht,hcop⟩
  · exact Or.inl ⟨square_exact hq hcop,sub_eq_zero.mp (by rw [he,ht,mul_zero])⟩
  · rw [Int.natAbs_natCast] at hcop
    exact Or.inr ⟨square_absent hcop,sub_ne_zero.mp (by
      rw [he]; exact mul_ne_zero (by exact_mod_cast (show 0 < Δ from h.pos).ne') ht)⟩
end
end E257.Box
end

/- StageGcd257 -/
section
namespace E257.Box
open Finset CRT
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C y r r' : ℕ}

theorem divides_added (B Δ C : ℕ) (w : Pick S K m) : slope B Δ C w ∣ added S K m B Δ C :=
  (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
    (dvd_prod_of_mem (@factor S K m B Δ C) (mem_univ w))

variable (h : Selected S K H m R A B Λ s k Δ C)
include h
theorem Selected.added_pos : 0 < added S K m B Δ C :=
  prod_pos fun i _ => pow_pos (Nat.zero_lt_of_lt (h.bank.lower i)) _

theorem Selected.gcd_stage (hc : Classes S K m B Δ C r r')
    {f : ℕ → ℤ} (hr : Ready S K B R f) (hj : 1 ≤ j) (hj' : j ≤ H)
    {w : Pick S K m} (hy : At r' (modulus S K m B Δ C) y (shift B Δ C w (f j))) :
    let V := added S K m B Δ C
    let d := slope B Δ C w
    Spare V (Nat.gcd y V) ∧
      ∃ e : ℕ, Nat.gcd y V = d*e ∧ e.Coprime d ∧ e ∣ V ∧ (K+1 ≤ j → e = 1) := by
  let F := @factor S K m B Δ C
  let G := fun v => Nat.gcd y (F v)
  let V := added S K m B Δ C
  let d := slope B Δ C w
  have h1 (v) := h.gcd_one_label hc hr hj hj' hy v
  have h2 (v) : Spare (F v) (Nat.gcd y (F v)) := by
    rcases h1 v with ⟨h2,_⟩|⟨h2,_⟩
    · unfold F; rw [h2]; exact Spare.square _
    · unfold F; rw [h2]; exact Spare.one _
  have hw : G w = d := by
    rcases h1 w with ⟨he,_⟩|⟨_,hne⟩
    · exact he
    · exact (hne rfl).elim
  let e := ∏ v ∈ univ.erase w, G v
  have he : Nat.gcd y V = d*e := by
    unfold V
    rw [added,h.pair.gcd_prod]
    change (∏ v, G v) = d * e
    rw [← mul_prod_erase _ _ (mem_univ w),hw]
  refine ⟨h.pair.spare_prod y univ h2,e,he,?_,?_,?_⟩
  · apply Nat.Coprime.prod_left
    intro v hv
    exact ((h.bank.coprime v w (mem_erase.mp hv).1).pow_left 2).of_dvd_left
      (Nat.gcd_dvd_right _ _)
  · have h3 := Nat.gcd_dvd_right y V
    rw [he] at h3
    exact (dvd_mul_left _ _).trans h3
  · intro hjK
    apply prod_eq_one
    intro v hv
    rcases h1 v with ⟨_,he⟩|⟨he,_⟩
    · exact ((mem_erase.mp hv).1 (h.distinct hr hr hjK hj' hj hj' he).2.symm).elim
    · exact he

theorem Selected.modulus_pos : 0 < modulus S K m B Δ C := Nat.mul_pos h.pos h.added_pos

theorem Selected.slope_pos (w : Pick S K m) : 0 < slope B Δ C w :=
  Nat.zero_lt_of_lt (h.bank.lower w)
end
end E257.Box
end

/- Series257 -/
section
/- Arbitrary positive supports and integer bases. Line references are to the
   308-line source of 25 December. The power-series argument adapts Erdos69. -/
open Finset
namespace E257
noncomputable section
open scoped Classical
variable (A : Set ℕ) (b : ℕ)
def wt (d : ℕ) : ℤ := if d ∈ A then 1 else 0
def F (n : ℕ) : ℤ := ∑ d ∈ n.divisors, wt A d
def term (m d : ℕ) : ℝ :=
  if d ∈ A ∧ d ≠ 0 then (b:ℝ)^(m%d) / ((b:ℝ)^d - 1) else 0
def T (m : ℕ) : ℝ := ∑' d, term A b m d
def S : ℝ := ∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0

theorem initial : T A b 0 = S A b := by
  apply tsum_congr
  intro d
  by_cases hd : d = 0
  · simp [term,hd]
  · simp [term,hd]

variable {b} (hb : 2 ≤ b)
include hb
theorem denom {d : ℕ} (hd : d ≠ 0) : 0 < (b:ℝ)^d - 1 := by
  have h : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  exact sub_pos.mpr (one_lt_pow₀ h hd)

theorem term_sum (m : ℕ) : Summable (term A b m) := by
  have hb2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h : (1:ℝ) < b := by linarith
  have hp : 0 < (b:ℝ) := by linarith
  have hg := (summable_geometric_of_lt_one (r := 1/(b:ℝ)) (by positivity)
    ((div_lt_one hp).mpr h)).mul_left (2*(b:ℝ)^m)
  apply Summable.of_nonneg_of_le _ _ hg
  · intro d
    unfold term
    split
    · rename_i hd
      exact div_nonneg (by positivity) (denom hb hd.2).le
    · exact le_rfl
  · intro d
    unfold term
    split
    · rename_i hd
      have hi : (2:ℝ) ≤ (b:ℝ)^d :=
        hb2.trans (by simpa using pow_le_pow_right₀ h.le (Nat.pos_of_ne_zero hd.2))
      have he := pow_le_pow_right₀ h.le (Nat.mod_le m d)
      have hr := denom hb hd.2
      rw [div_pow,one_pow]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (b:ℝ)^d by positivity),
        mul_nonneg (show 0 ≤ (b:ℝ)^m by positivity) (sub_nonneg.mpr hi)]
    · positivity

theorem strict (hi : A.Infinite) {m : ℕ} (hm : 0 < m) : T A b 0 < T A b m := by
  obtain ⟨d,hd,hdm⟩ := hi.exists_gt m
  have hh : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  apply Summable.tsum_lt_tsum (i:=d) _ _ (term_sum A hb 0) (term_sum A hb m)
  · intro t
    simp only [term,Nat.zero_mod,pow_zero]
    split
    · rename_i ht
      exact div_le_div_of_nonneg_right (one_le_pow₀ hh.le) (denom hb ht.2).le
    · exact le_rfl
  · have hd0 : d ≠ 0 := by omega
    simp only [term,if_pos (And.intro hd hd0),Nat.zero_mod,pow_zero,Nat.mod_eq_of_lt hdm]
    exact (div_lt_div_iff_of_pos_right (denom hb hd0)).mpr (one_lt_pow₀ hh hm.ne')

theorem term_step (m d : ℕ) :
    b * term A b m d - term A b (m+1) d =
    if d ∈ (m+1).divisors then (wt A d : ℝ) else 0 := by
  by_cases hA : d ∈ A
  · by_cases h : d = 0
    · simp [h,term,Nat.mem_divisors]
    have hd := Nat.pos_of_ne_zero h
    have r := Nat.mod_lt m hd
    have hs := denom hb h
    have e : (m+1)%d = (m%d + 1)%d := (Nat.mod_add_mod _ _ _).symm
    simp only [term,if_pos (And.intro hA h),wt,if_pos hA,Nat.mem_divisors,
      Int.cast_one,Nat.dvd_iff_mod_eq_zero, e]
    by_cases h1 : m%d + 1 = d
    · rw [h1,Nat.mod_self,if_pos ⟨rfl,by omega⟩,pow_zero]
      field_simp
      rw [show (b:ℝ)^d = (b:ℝ)^(m%d) * b from (congrArg (fun j => (b:ℝ)^j) h1.symm).trans (pow_succ _ _)]
      ring
    · rw [Nat.mod_eq_of_lt (show m%d+1 < d by omega), if_neg (by omega), pow_succ]
      ring
  · simp [term,hA,wt]

theorem step (m : ℕ) : (b:ℝ) * T A b m - T A b (m+1) = F A (m+1) := by
  unfold T
  rw [← tsum_mul_left, ← ((term_sum A hb m).mul_left _).tsum_sub (term_sum A hb (m+1))]
  simp_rw [term_step A hb]
  rw [tsum_eq_sum (s:=(m+1).divisors) (fun d hd => if_neg hd)]
  simp only [F,Int.cast_sum]
  exact sum_congr rfl fun d hd => if_pos hd

/-- Existence of one positive denominator and an integral scaled tail at every depth. -/
theorem integer_tails (hr : ¬ Irrational (S A b)) :
    ∃ D : ℤ, 0 < D ∧ ∃ u : ℕ → ℤ,
      (∀ m, (u m : ℝ) = D * T A b m) ∧
      ∀ m, u (m+1) = b * u m - D * F A (m+1) := by
  rw [irrational_iff_ne_rational] at hr
  push Not at hr
  obtain ⟨x,y,hy,h⟩ := hr
  have h0 : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  let D := y*y
  have hi : ∀ m, ∃ z : ℤ, (z:ℝ) = D * T A b m := by
    intro m
    induction m with
    | zero =>
      refine ⟨x*y, ?_⟩
      rw [initial,h]
      dsimp [D]
      push_cast
      field_simp
    | succ m ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨b*z-D*F A (m+1),?_⟩
      push_cast
      rw [hz]
      linear_combination (D:ℝ) * step A hb m
  choose u hu using hi
  refine ⟨D,mul_self_pos.mpr hy,u,hu,?_⟩
  intro m
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [hu,hu]
  linear_combination -(D:ℝ) * step A hb m

theorem unit_gap (hi : A.Infinite) {D : ℤ} (hD : 0 < D) {u : ℕ → ℤ}
    (hu : ∀ m, (u m : ℝ) = D * T A b m) {m : ℕ} (hm : 0 < m) :
    u 0 + 1 ≤ u m := by
  have h := mul_lt_mul_of_pos_left (strict A hb hi hm) (show 0 < (D:ℝ) by exact_mod_cast hD)
  rw [← hu,← hu] at h
  exact Int.add_one_le_of_lt (by exact_mod_cast h)

omit hb in
theorem backward {u : ℕ → ℤ} {D : ℤ}
    (hu : ∀ m, u (m+1) = b * u m - D * F A (m+1)) (m K : ℕ) :
    u (m+K) = (b:ℤ)^K * u m - D * ∑ j ∈ range K, (b:ℤ)^(K-1-j) * F A (m+j+1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc,hu,ih,sum_range_succ]
    have h : (∑ j ∈ range K, (b:ℤ)^(K+1-1-j) * F A (m+j+1)) =
        b * ∑ j ∈ range K, (b:ℤ)^(K-1-j) * F A (m+j+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show K+1-1-j = K-1-j+1 by omega,pow_succ]
      ring
    rw [h,pow_succ,show K+1-1-K=0 by omega,pow_zero]
    ring
end
end E257
end

/- Layers257 -/
section
/- Lines 57–63, 249–258 and 275–284. Label and depth indices start at zero. -/
open Finset
namespace E257
noncomputable section
open scoped Classical
def meets (L : ℕ → ℕ) (k d : ℕ) := ∀ i < k, ¬ Nat.Coprime d (L i)
def G (A : Set ℕ) (L : ℕ → ℕ) (k n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors with meets L k d, wt A d

structure Scale where
  s : ℕ
  X : ℝ
  U : ℝ
  Z : ℝ
  banned : Finset ℕ

def freePart (P : Scale) (e : ℕ) : Prop :=
  Squarefree e ∧ ∀ p : ℕ, p.Prime → p ∣ e → P.Z < p ∧ p ∉ P.banned

def Witness (A : Set ℕ) (P : Scale) : Prop :=
  ∃ d : ℕ, d ∈ A ∧ (d:ℝ) ≤ 3 * P.X ∧ P.s < d.primeFactors.card ∧
    d.primeFactors.card ≤ d.primeFactorsList.length ∧ (d.primeFactorsList.length:ℝ) ≤ P.U ∧
    ∃ c e : ℕ, d = c*e ∧ (c:ℝ) ≤ P.X ^ (1 / P.U^2) ∧ 1 < e ∧ freePart P e

structure Good (P : Scale) (n c : ℕ) : Prop where
  nz : n ≠ 0
  size : (n:ℝ) ≤ 3 * P.X
  budget : (n.primeFactorsList.length:ℝ) ≤ P.U
  small : (c:ℝ) ≤ P.X ^ (1 / P.U^2)
  split : ∃ e, n = c * e ∧ freePart P e

structure Labels (P : Scale) (L : ℕ → ℕ) : Prop where
  disj : ∀ i < P.s, ∀ j < P.s, i ≠ j → Nat.Coprime (L i) (L j)
  small : ∀ i < P.s, ∀ p : ℕ, p.Prime → p ∣ L i → (p:ℝ) ≤ P.Z

variable {A : Set ℕ} {P : Scale} {L y : ℕ → ℕ}
theorem G_zero (A : Set ℕ) (L : ℕ → ℕ) (n : ℕ) : G A L 0 n = F A n := by
  simp [G,meets,F]

theorem G_step (A : Set ℕ) (L : ℕ → ℕ) (k n : ℕ) (hn : n ≠ 0)
    (hl : L k ≠ 0) (hc : Nat.Coprime n (L k)) :
    G A L k n = G A L k (L k * n) - G A L (k+1) (L k * n) := by
  let B := (L k*n).divisors.filter (meets L k)
  have h1 : B.filter (fun d => Nat.Coprime d (L k)) = n.divisors.filter (meets L k) := by
    ext d
    simp only [B,mem_filter,Nat.mem_divisors,Nat.mul_ne_zero hl hn,hn,ne_eq,
      not_false_eq_true,and_true]
    exact ⟨fun ⟨⟨hd,hm⟩,h⟩ => ⟨h.dvd_of_dvd_mul_left hd,hm⟩,
      fun ⟨hd,hm⟩ => ⟨⟨hd.trans (dvd_mul_left _ _),hm⟩,hc.of_dvd_left hd⟩⟩
  have h2 : B.filter (fun d => ¬ Nat.Coprime d (L k)) =
      (L k*n).divisors.filter (meets L (k+1)) := by
    ext d
    simp only [B,mem_filter,meets,Nat.forall_lt_succ_right,and_assoc]
  have a := sum_filter_add_sum_filter_not B (fun d => Nat.Coprime d (L k)) (wt A)
  rw [h1,h2] at a
  exact eq_sub_of_add_eq a

theorem telescope (A : Set ℕ) (L y : ℕ → ℕ) (s : ℕ)
    (nz : ∀ i ≤ s, y i ≠ 0)
    (next : ∀ i < s, y (i+1) = L i * y i ∧ Nat.Coprime (y i) (L i)) :
    F A (y 0) = (∑ i ∈ range s, (-1:ℤ)^i * G A L i (y (i+1))) +
                  (-1:ℤ)^s * G A L s (y s) := by
  let v : ℕ → ℤ := fun i => (-1:ℤ)^i * G A L i (y i)
  have a : ∀ i < s, (-1:ℤ)^i * G A L i (y (i+1)) = v i - v (i+1) := by
    intro i hi
    obtain ⟨he,hc⟩ := next i hi
    have hl : L i ≠ 0 := by
      intro h
      apply nz (i+1) hi
      rw [he,h,zero_mul]
    dsimp [v]
    rw [G_step A L i (y i) (nz i hi.le) hl hc, ← he,pow_succ]
    ring
  rw [sum_congr rfl (fun i hi => a i (mem_range.mp hi)),sum_range_sub']
  simp [v,G_zero]

theorem many_factors {d p : ℕ} (hl : Labels P L) (hm : meets L P.s d)
    (hd : d ≠ 0) (hp : p.Prime) (pd : p ∣ d) (large : P.Z < p) :
    P.s < d.primeFactors.card := by
  have ex : ∀ i : Fin P.s, ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q ∣ L i :=
    fun i => Nat.Prime.not_coprime_iff_dvd.mp (hm i i.isLt)
  choose q hq using ex
  have hinj : Function.Injective q := by
    intro i j hij
    by_contra h
    have hcp := hl.disj i i.isLt j j.isLt (fun he => h (Fin.ext he))
    have a := Nat.dvd_gcd (hq i).2.2 (show q i ∣ L j by rw [hij]; exact (hq j).2.2)
    rw [hcp.gcd_eq_one] at a
    exact (hq i).1.not_dvd_one a
  have sub : univ.image q ⊆ d.primeFactors.erase p := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    refine mem_erase.mpr ⟨?_,Nat.mem_primeFactors.mpr ⟨(hq i).1,(hq i).2.1,hd⟩⟩
    intro he
    have h := hl.small i i.isLt (q i) (hq i).1 (hq i).2.2
    rw [he] at h
    exact not_lt_of_ge h large
  have m : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,pd,hd⟩
  have a := card_le_card sub
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,card_erase_of_mem m] at a
  have := card_pos.mpr (show d.primeFactors.Nonempty from ⟨p,m⟩)
  omega

theorem cutoff {n c d : ℕ} (hg : Good P n c) (hl : Labels P L)
    (ha : d ∈ A) (hd : d ∣ n) (hm : meets L P.s d) (hn : ¬ d ∣ c) :
    Witness A P := by
  obtain ⟨e,he,hsq,hpr⟩ := hg.split
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hg.nz hd
  have hc : c ≠ 0 := by intro h; exact hg.nz (by rw [he,h,zero_mul])
  obtain ⟨a,r,ha',hr,har⟩ := Nat.dvd_mul.mp (he ▸ hd : d ∣ c * e)
  have hr0 : r ≠ 0 := by intro h; exact hd0 (by rw [← har,h,mul_zero])
  have hr1 : r ≠ 1 := by intro h; apply hn; rw [← har,h,mul_one]; exact ha'
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hr1
  have hpn : p ∣ d := by rw [← har]; exact hpd.trans (dvd_mul_left _ _)
  refine ⟨d,ha,le_trans ?_ hg.size,many_factors hl hm hd0 hp hpn
    (hpr p hp (hpd.trans hr)).1,?_,le_trans ?_ hg.budget,a,r,har.symm,
    le_trans ?_ hg.small,by omega,hsq.squarefree_of_dvd hr,?_⟩
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hg.nz) hd
  · exact List.toFinset_card_le _
  · exact_mod_cast (Nat.primeFactorsList_sublist_of_dvd hd hg.nz).length_le
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hc) ha'
  · exact fun q hq hqr => hpr q hq (hqr.trans hr)

theorem fixed {n c : ℕ} (hg : Good P n c) (hl : Labels P L)
    (hn : ¬ Witness A P) : G A L P.s n = G A L P.s c := by
  obtain ⟨e,he,_⟩ := hg.split
  have hcn : c ∣ n := ⟨e,he⟩
  have hc := ne_zero_of_dvd_ne_zero hg.nz hcn
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h1).trans hcn,hg.nz⟩,h2⟩
  · intro d hdn hdc
    obtain ⟨h1,h2⟩ := mem_filter.mp hdn
    apply if_neg
    intro ha
    exact hn (cutoff hg hl ha (Nat.dvd_of_mem_divisors h1) h2
      fun h => hdc (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,hc⟩,h2⟩))
end
end E257
end

/- Matrix257 -/
section
/- The block identity and the determinant size estimate are from C. M. Hong's
   Erdos69.lean, lines 225–263. The last theorem allows arbitrary base and
   nonuniform diagonal targets. -/
open Matrix Finset
namespace E257
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem det_divisible (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (E : Matrix ι ι ℤ) (z : ℤ) (hz : z ≠ 0) (hs : Fintype.card κ ≤ Fintype.card ι) :
    z ^ (Fintype.card ι - Fintype.card κ) ∣ (A * B + z • E).det := by
  have h :
      fromBlocks (1 : Matrix κ κ ℤ) (-B) A (z • E) *
        fromBlocks (z • (1 : Matrix κ κ ℤ)) (0 : Matrix κ ι ℤ) (0 : Matrix ι κ ℤ) 1 =
      fromBlocks (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ) (0 : Matrix ι κ ℤ)
        (z • (1 : Matrix ι ι ℤ)) * fromBlocks (z • (1 : Matrix κ κ ℤ)) (-B) A E := by
    simp only [fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, det_fromBlocks_one₁₁, Matrix.mul_neg, sub_neg_eq_add,
      det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_smul, det_smul,
      det_one, det_one, mul_one, mul_one, mul_one, one_mul, add_comm] at hd
  refine ⟨(fromBlocks (z • (1 : Matrix κ κ ℤ)) (-B) A E).det, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card κ) hz)
  rw [hd, mul_right_comm (z ^ (_ - _)), ← pow_add, Nat.sub_add_cancel hs]

theorem det_bound (V : Matrix ι ι ℤ) :
    |V.det| ≤ ∏ j, ∑ i, |V i j| := by
  classical
  let f : (ι → ι) → ℤ := fun g => ∏ i, |V (g i) i|
  let e : Equiv.Perm ι → (ι → ι) := fun σ => σ
  have inj : Function.Injective e := by
    intro a b hab
    exact Equiv.ext (congrFun hab)
  rw [Matrix.det_apply', Fintype.prod_sum (fun j i => |V i j|)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ σ : Equiv.Perm ι, f (e σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [abs_mul]
      have ha : |((↑(Equiv.Perm.sign σ) : ℤ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      simp only [Int.cast_id, ha, one_mul]
      exact map_prod (absHom : ℤ →*₀ ℤ) _ _
    _ = ∑ g ∈ univ.image e, f g := (Finset.sum_image inj.injOn).symm
    _ ≤ ∑ g, f g := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem impossible_matrix (V : Matrix ι ι ℤ) (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (E : Matrix ι ι ℤ) {b K : ℕ} (hb : 2 ≤ b)
    (hs : Fintype.card κ ≤ Fintype.card ι)
    (fac : V = A * B + (b:ℤ)^K • E)
    (hcol : ∀ j, (∑ i ∈ univ.erase j, |V i j|) < |V j j|)
    (hg : (∏ j, ∑ i, |V i j|) < (b:ℤ)^(K * (Fintype.card ι - Fintype.card κ))) :
    False := by
  have hb' : 0 < (b:ℤ) := by omega
  have hd := det_divisible A B E ((b:ℤ)^K) (by positivity) hs
  rw [← fac, ← pow_mul] at hd
  have hne : V.det ≠ 0 := by
    intro h
    have he : (V.map (fun x => (x:ℝ))).det = 0 := by
      rw [← Int.cast_det, h, Int.cast_zero]
    refine (det_ne_zero_of_sum_col_lt_diag ?_) he
    intro j
    simp only [Matrix.map_apply, Real.norm_eq_abs]
    exact_mod_cast hcol j
  have aux : V.det ∣ |V.det| := by
    rcases le_total 0 V.det with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact ⟨-1, by ring⟩
  have low := Int.le_of_dvd (abs_pos.mpr hne) (hd.trans aux)
  exact (not_lt.mpr (low.trans (det_bound V))) hg
end E257
end

/- Bridge257 -/
section
open Finset Matrix
namespace E257
noncomputable section
open scoped Classical

/-- A finite array of paths as in sections 3 and 4. Row i, column j, early
    depth h+1, stage l. The code combines the slice and the outgoing shift.
    No determinant, rank or constancy of the terminal divisor sum is assumed. -/
structure Paths (P : Scale) (K N r : ℕ) where
  start : Fin N → Fin N → ℕ
  y : Fin N → Fin N → ℕ → ℕ → ℕ
  lab : Fin N → ℕ → ℕ
  core : Fin N → ℕ → ℕ
  code : ℕ → ℕ → Fin N → Fin r
  independent : ∀ i, Labels P (lab i)
  init : ∀ i j h, h < K → y i j h 0 = start i j + h + 1
  nz : ∀ i j h, h < K → ∀ l ≤ P.s, y i j h l ≠ 0
  link : ∀ i j h, h < K → ∀ l < P.s, y i j h (l+1) = lab i l * y i j h l ∧
    Nat.Coprime (y i j h l) (lab i l)
  clean : ∀ i j h, h < K → Good P (y i j h P.s) (core i h)
  fiber : ∀ h < K, ∀ l < P.s, ∀ i i', code h l i = code h l i' →
    (∀ j, y i j h (l+1) = y i' j h (l+1)) ∧ (∀ u < l, lab i u = lab i' u)

variable {P : Scale} {K N r b : ℕ} (A : Set ℕ)
abbrev Slot (K s r : ℕ) := Option (Fin K × Fin s × Fin r)

theorem G_prefix {L L' : ℕ → ℕ} {l : ℕ} (he : ∀ u < l, L u = L' u) (v : ℕ) :
    G A L l v = G A L' l v := by
  have eq : meets L l = meets L' l := by
    funext d
    exact propext ⟨fun H u hu => by rw [← he u hu]; exact H u hu,
                    fun H u hu => by rw [he u hu]; exact H u hu⟩
  unfold G
  congr 1
  ext d
  simp only [mem_filter,eq]

variable (a : Paths P K N r)
theorem compress :
    ∃ g : ℕ → ℕ → Fin r → Fin N → ℤ, ∀ h < K, ∀ l < P.s, ∀ i j,
      g h l (a.code h l i) j = G A (a.lab i) l (a.y i j h (l+1)) := by
  have H : ∀ h l z j, ∃ v : ℤ, h < K → l < P.s → ∀ i, a.code h l i = z →
      v = G A (a.lab i) l (a.y i j h (l+1)) := by
    intro h l z j
    by_cases h0 : ∃ i, a.code h l i = z
    · obtain ⟨i,hi⟩ := h0
      refine ⟨G A (a.lab i) l (a.y i j h (l+1)),?_⟩
      intro hh hl i' hi'
      obtain ⟨hy,hL⟩ := a.fiber h hh l hl i i' (hi.trans hi'.symm)
      rw [hy j,G_prefix A hL]
    · exact ⟨0,fun _ _ i hi => (h0 ⟨i,hi⟩).elim⟩
  choose g hg using H
  exact ⟨g,fun h hh l hl i j => hg h l _ j hh hl i rfl⟩

def early (b : ℕ) (i j : Fin N) : ℤ :=
  ∑ h ∈ range K, (b:ℤ)^(K-1-h) * F A (a.start i j+h+1)

theorem early_factor (hn : ¬ Witness A P) (b : ℕ) :
    ∃ (R : Matrix (Fin N) (Slot K P.s r) ℤ) (C : Matrix (Slot K P.s r) (Fin N) ℤ),
       ∀ i j, early A a b i j = (R*C) i j := by
  obtain ⟨g,hg⟩ := compress A a
  let w := fun h : ℕ => (b:ℤ)^(K-1-h)
  let last := fun (i : Fin N) (h : ℕ) => (-1:ℤ)^P.s * G A (a.lab i) P.s (a.core i h)
  let R : Matrix (Fin N) (Slot K P.s r) ℤ := Matrix.of fun i k =>
    match k with
    | none => ∑ h ∈ range K, w h * last i h
    | some (h,l,z) => if z = a.code h l i then w h * (-1:ℤ)^l.val else 0
  let C : Matrix (Slot K P.s r) (Fin N) ℤ := Matrix.of fun k j =>
    match k with
    | none => 1
    | some (h,l,z) => g h l z j
  refine ⟨R,C,?_⟩
  intro i j
  unfold early
  rw [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [R,C,Matrix.of_apply,mul_one,Fintype.sum_prod_type,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  have ht := telescope A (a.lab i) (a.y i j h) P.s (a.nz i j h h.isLt) (a.link i j h h.isLt)
  rw [a.init i j h h.isLt,fixed (a.clean i j h h.isLt) (a.independent i) hn,
    ← Fin.sum_univ_eq_sum_range] at ht
  rw [ht,mul_add,mul_sum,add_comm]
  apply congrArg (fun z => w h * last i h + z)
  apply sum_congr rfl
  intro l _
  rw [hg h h.isLt l l.isLt,mul_assoc]

/-- The remaining analytic and construction input at one scale. No integer
    tail sequence or algebraic factorization appears in these hypotheses. -/
structure Sample (A : Set ℕ) (b D : ℕ) (P : Scale) where
  K : ℕ
  N : ℕ
  r : ℕ
  paths : Paths P K N r
  budget : 1 + K * P.s * r ≤ N
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  dominant : ∀ j, (∑ i ∈ univ.erase j, |T A b (paths.start i j + K)|) <
    |T A b (paths.start j j + K)|
  small : ∀ j, (D:ℝ) * (∑ i, |T A b (paths.start i j + K)|) ≤ bound
  size : bound ^ N < (b:ℝ) ^ (K * (N - (1 + K * P.s * r)))

theorem reject {D : ℕ} (hD : 0 < D) (hb : 2 ≤ b)
    (u : ℕ → ℤ) (hu : ∀ m, (u m : ℝ) = D * T A b m)
    (stepU : ∀ m, u (m+1) = b * u m - D * F A (m+1))
    (x : Sample A b D P) : Witness A P := by
  by_contra hn
  obtain ⟨R,C,fac⟩ := early_factor A x.paths hn b
  let V : Matrix (Fin x.N) (Fin x.N) ℤ := Matrix.of fun i j => u (x.paths.start i j+x.K)
  let E : Matrix (Fin x.N) (Fin x.N) ℤ := Matrix.of fun i j => u (x.paths.start i j)
  have hc : Fintype.card (Slot x.K P.s x.r) = 1 + x.K * P.s * x.r := by
    simp [Slot,mul_assoc,add_comm]
  have hv : ∀ i j, (↑|V i j| : ℝ) = (D:ℝ) * |T A b (x.paths.start i j + x.K)| := by
    intro i j
    simp only [V,of_apply,Int.cast_abs,hu,abs_mul,Nat.abs_cast]
  apply impossible_matrix V ((-(D:ℤ)) • R) C E (K:=x.K) hb
  · rw [hc,Fintype.card_fin]
    exact x.budget
  · ext i j
    rw [Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,← fac]
    simp only [V,E,of_apply,backward A stepU,early]
    ring
  · intro j
    apply (Int.cast_lt (R:=ℝ)).mp
    rw [Int.cast_sum,hv]
    simp_rw [hv]
    rw [← mul_sum]
    exact mul_lt_mul_of_pos_left (x.dominant j) (by positivity)
  · rw [hc,Fintype.card_fin]
    apply (Int.cast_lt (R:=ℝ)).mp
    rw [Int.cast_prod,Int.cast_pow,Int.cast_natCast]
    refine lt_of_le_of_lt ?_ x.size
    have aux : (∏ _ : Fin x.N, x.bound) = x.bound ^ x.N := by simp
    rw [← aux]
    apply prod_le_prod₀
    · intro i _; exact_mod_cast (show 0 ≤ ∑ j, |V j i| from sum_nonneg fun j _ => abs_nonneg _)
    · intro j _
      rw [Int.cast_sum]
      simp_rw [hv]
      rw [← mul_sum]
      exact x.small j

theorem scale_of_rational (hb : 2 ≤ b) (hr : ¬ Irrational (S A b)) :
    ∃ D : ℕ, 0 < D ∧ ∀ Q : Scale, Nonempty (Sample A b D Q) → Witness A Q := by
  obtain ⟨q,hq,u,hu,hs⟩ := integer_tails A hb hr
  refine ⟨q.toNat,by omega,?_⟩
  intro Q hx
  obtain ⟨x⟩ := hx
  apply reject A (by omega) hb u _ _ x
  · intro m
    rw [hu,← Int.cast_natCast,Int.toNat_of_nonneg hq.le]
  · intro m
    rw [hs,Int.toNat_of_nonneg hq.le]
end
end E257
end

/- Signal257 -/
section
open Finset
namespace E257
noncomputable section
open scoped Classical
variable (A : Set ℕ) {b D K N r : ℕ} {P : Scale}

theorem T_pos (hb : 2 ≤ b) (m : ℕ) : 0 ≤ T A b m := by
  apply tsum_nonneg
  intro d
  unfold term
  split
  · rename_i h
    exact div_nonneg (by positivity) (denom hb h.2).le
  · exact le_rfl

/-- Lemma 4, the deterministic inference from a short remaining tail. -/
theorem surplus (hb : 2 ≤ b) (hi : A.Infinite) {q : ℤ} (hq : 0 < q)
    {u : ℕ → ℤ} (hu : ∀ m, (u m : ℝ) = q * T A b m)
    (hs : ∀ m, u (m+1) = b * u m - q * F A (m+1)) {m R : ℕ} (hm : 0 < m)
    (hr : u (m+R) < (b:ℤ)^R) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ R ∧ ∃ d ∈ A, d ∣ m+j ∧ ¬ d ∣ j := by
  by_contra! hn
  have le : ∀ i ∈ range R, F A (m+i+1) ≤ F A (0+i+1) := by
    intro i hi'
    have hr' := mem_range.mp hi'
    rw [zero_add,add_assoc]
    let f := fun n : ℕ => n.divisors.filter (· ∈ A)
    have hsub : f (m+(i+1)) ⊆ f (i+1) := by
      intro d hd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hn (i+1) (by omega) hr' d h₂
        (Nat.mem_divisors.mp h₁).1,by omega⟩,h₂⟩
    simpa [f,F,wt,← sum_filter] using (show (↑(f (m+(i+1))).card : ℤ) ≤ (f (i+1)).card by
      exact_mod_cast card_le_card hsub)
  have hle := sum_le_sum (s:=range R) fun i hi' =>
    mul_le_mul_of_nonneg_left (le i hi') (show (0:ℤ) ≤ (b:ℤ)^(R-1-i) by positivity)
  have huR : 0 ≤ u (0+R) := by
    suffices he : (0:ℝ) ≤ (u (0+R) : ℝ) by exact_mod_cast he
    rw [hu]
    exact mul_nonneg (by positivity) (T_pos A hb _)
  rw [backward A hs] at huR hr
  have hgap := unit_gap A hb hi hq hu hm
  linarith [mul_le_mul_of_nonneg_left hle hq.le,
    mul_le_mul_of_nonneg_left hgap (show (0:ℤ) ≤ (b:ℤ)^R by positivity)]

/-- Unscaled cost of off-diagonal signal terms and all later tails. -/
def error (b : ℕ) (p : Paths P K N r) (j : Fin N) :=
  (∑ i ∈ univ.erase j, (F A (p.start i j + K + 1) : ℝ)) +
    ∑ i, T A b (p.start i j + K + 1)

/-- Finite estimates needed before the matrix argument, lines 260–270. -/
structure Signals (b D : ℕ) (P : Scale) (K : ℕ) where
  N : ℕ
  r : ℕ
  p : Paths P K N r
  budget : 1 + K * P.s * r ≤ N
  t : ℝ
  lo : 1 < t
  high : ℝ
  diag : ∀ j, t ≤ (F A (p.start j j + K + 1) : ℝ)
  cap : ∀ j, (F A (p.start j j + K + 1) : ℝ) ≤ high
  noise : ∀ j, error A b p j ≤ Real.sqrt t
  bound : ℝ
  pos : 0 ≤ bound
  scaled : (D:ℝ) * (high + Real.sqrt t) ≤ b * bound
  size : bound ^ N < (b:ℝ) ^ (K * (N - (1 + K * P.s * r)))

theorem to_sample (hb : 2 ≤ b) (x : Signals A b D P K) : Nonempty (Sample A b D P) := by
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have small : Real.sqrt x.t < x.t := by
    nlinarith [x.lo, Real.sq_sqrt (show 0 ≤ x.t by linarith [x.lo])]
  have main : ∀ j, b * (∑ i, |T A b (x.p.start i j + K)|) =
      error A b x.p j + (F A (x.p.start j j+K+1) : ℝ) := by
    intro j
    simp_rw [abs_of_nonneg (T_pos A hb _)]
    rw [mul_sum]
    have ha (i) := sub_eq_iff_eq_add.mp (step A hb (x.p.start i j+K))
    simp_rw [ha,sum_add_distrib]
    unfold error
    rw [add_right_comm, sum_erase_add _ _ (mem_univ j)]
  refine ⟨⟨K,x.N,x.r,x.p,x.budget,x.bound,x.pos,?_,?_,x.size⟩⟩
  · intro j
    have h := main j
    rw [← sum_erase_add _ _ (mem_univ j),mul_add,abs_of_nonneg (T_pos A hb _)] at h
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [abs_of_nonneg (T_pos A hb _)]
    linarith [step A hb (x.p.start j j+K),T_pos A hb (x.p.start j j+K+1),x.diag j,x.noise j]
  · intro j
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_left_comm,main]
    exact (mul_le_mul_of_nonneg_left (by linarith [x.cap j,x.noise j])
      (show (0:ℝ) ≤ D by positivity)).trans x.scaled
end
end E257
end

/- Lambert257 -/
section
/- The sum over future multiples, including the exchange of both infinite sums. -/
open Finset
namespace E257
noncomputable section
open scoped Classical
variable (A : Set ℕ) {b : ℕ} (hb : 2 ≤ b)
def entry (b d n : ℕ) : ℝ :=
  if d ∈ n.divisors then (wt A d:ℝ) * (1/(b:ℝ))^n else 0

include hb
theorem row (d : ℕ) : HasSum (entry A b d) (term A b 0 d) := by
  by_cases hd : d ∈ A ∧ d ≠ 0
  · let f : ℕ → ℕ := fun i => d * (i+1)
    have inj : Function.Injective f := fun i j h =>
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.2) h)
    have hz : ∀ x ∉ Set.range f, entry A b d x = 0 := by
      intro x hx
      apply if_neg
      intro h
      obtain ⟨⟨m,rfl⟩,h0⟩ := Nat.mem_divisors.mp h
      cases m with
      | zero => simp at h0
      | succ m => exact hx ⟨m,rfl⟩
    apply (inj.hasSum_iff hz).mp
    have hh : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have bp : (0:ℝ) < b := by linarith
    have hr : (1/(b:ℝ))^d < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one bp).mpr hh) hd.2
    have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left ((1/(b:ℝ))^d)
    have eq : term A b 0 d = (1/(b:ℝ))^d * (1-(1/(b:ℝ))^d)⁻¹ := by
      have := denom hb hd.2
      simp only [term,if_pos hd,Nat.zero_mod,pow_zero,div_pow,one_pow]
      field_simp
    rw [eq]
    refine h.congr_fun ?_
    intro i
    have hm : d ∈ (f i).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, Nat.mul_ne_zero hd.2 (Nat.succ_ne_zero i)⟩
    simp only [Function.comp_apply,entry,if_pos hm,f,pow_mul,pow_succ,wt,if_pos hd.1,Int.cast_one]
    ring
  · have hz : entry A b d = fun _ => 0 := by
      funext n
      by_cases hx : d ∈ A
      · have h0 : d = 0 := by by_contra h; exact hd ⟨hx,h⟩
        simp [entry,h0]
      · simp [entry,wt,hx]
    rw [hz,term,if_neg hd]
    exact hasSum_zero

theorem lambert_series : HasSum (fun n => (F A n:ℝ) * (1/(b:ℝ))^n) (S A b) := by
  have hs : Summable (Function.uncurry (entry A b)) := by
    apply (summable_prod_of_nonneg (fun a => by
      simp only [Function.uncurry,entry,wt]; split_ifs <;> positivity)).mpr
    refine ⟨fun d => (row A hb d).summable, ?_⟩
    simp only [Function.uncurry,fun d => (row A hb d).tsum_eq]
    exact term_sum A hb 0
  have col (n : ℕ) : (∑' d, entry A b d n) = (F A n:ℝ) * (1/(b:ℝ))^n := by
    rw [tsum_eq_sum (f:=fun d => entry A b d n) (s:=n.divisors) (fun d hd => if_neg hd)]
    simp only [F, Int.cast_sum, sum_mul]
    exact sum_congr rfl (fun d hd => if_pos hd)
  have hc := hs.prod_symm.prod.hasSum
  simp only [Function.uncurry, Prod.swap_prod_mk, col] at hc
  convert hc using 1
  rw [← initial]
  unfold T
  simpa only [fun d => (row A hb d).tsum_eq, col] using hs.tsum_comm.symm

theorem tail_series (m : ℕ) :
    HasSum (fun j : ℕ => (F A (m+j+1):ℝ) * (1/(b:ℝ))^(j+1)) (T A b m) := by
  induction m with
  | zero =>
    have h := (hasSum_nat_add_iff' 1).mpr (lambert_series A hb)
    simpa [initial,F] using h
  | succ m ih =>
    have h := ((hasSum_nat_add_iff' 1).mpr ih).mul_left (b:ℝ)
    have h0 : (b:ℝ) ≠ 0 := by positivity
    simp only [sum_range_one,add_zero,Nat.zero_add,pow_one] at h
    have eq : T A b (m+1) = (b:ℝ) * (T A b m - (F A (m+1):ℝ)*(1/b)) := by
      rw [mul_sub]
      have t := step A hb m
      rw [sub_eq_iff_eq_add.mp t]
      field_simp
      ring
    rw [eq]
    refine h.congr_fun ?_
    intro j
    rw [show m+1+j = m+(j+1) by omega,pow_succ _ (j+1)]
    field_simp
end
end E257
end

/- MeanF257 -/
section
namespace E257.Sieve
open Finset Real
open scoped Classical
noncomputable section
variable (A : Set ℕ) {S : Finset ℕ} {a W N n j : ℕ} {t : ℝ} {f : Fin 1 → ℕ → ℕ}

theorem tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1*p.2) := by
    intro k hk
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hk
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨hu,left_ne_zero_of_mul hne⟩,Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hne⟩⟩,he⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_product] at hh
  unfold tau
  exact_mod_cast hh

theorem F_bound (a : ℕ) : 0 ≤ (F A a:ℝ) ∧ (F A a:ℝ) ≤ tau a := by
  have h : F A a = ((a.divisors.filter (· ∈ A)).card : ℤ) := by
    simp [F,wt]
  rw [h,Int.cast_natCast]
  exact ⟨by positivity, Nat.cast_le.mpr (card_filter_le _ _)⟩

theorem F_sum (a W : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, (F A (val a W x):ℝ) ≤ tau (Nat.gcd a W) *
      ∑ x ∈ S, tau (quotient a W x) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  refine (F_bound A _).2.trans ?_
  conv_lhs => rw [val_factor]
  exact tau_mul _ _

def major (j : ℕ) := 40000000000000*(j:ℝ)^13*exp ((j:ℝ)/4)

theorem major_large (hj : 0 < j) : 40000000000000*(j:ℝ)^13 ≤ major j :=
  le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

theorem after_depth (ht : 1 < t) (hj : depth t < j) : t^2 ≤ exp ((j:ℝ)/4) := by
  have h : 100*log t ≤ (j:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hj.le)
  rw [← exp_log (show 0 < t^2 by positivity),log_pow]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem Column.mean_one (hc : Column S t 1 n W f) (ht : 1 < t)
    (hj : 0 < j) (hg : Nat.gcd (f 0 j) W ∣ j) (hb : Bounded S t (f 0 j) W) :
    ∑ x ∈ S, (F A (val (f 0 j) W x):ℝ) ≤ major j * S.card := by
  have hg1 := (tau_le_self _).trans (Nat.cast_le.mpr (Nat.le_of_dvd hj hg))
  have h0 : 0 ≤ tau (Nat.gcd (f 0 j) W) := by unfold tau; positivity
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  refine (F_sum A _ _ _).trans ?_
  by_cases h : j ≤ depth t
  · refine (mul_le_mul_of_nonneg_left (hc.short 0 j hj h hb) h0).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (major_large hj)) (by positivity)
    calc
      _ ≤ j * (meanBound 1 j * (j:ℝ)^2) := mul_le_mul hg1
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hg1 _) (by unfold meanBound; positivity))
        (by unfold meanBound; positivity) (by positivity)
      _ = _ := by unfold meanBound; push_cast; ring
  · refine (mul_le_mul_of_nonneg_left (hc.mean 0 j hb) h0).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ j * (132 * exp ((j:ℝ)/4)) := mul_le_mul hg1
        (mul_le_mul_of_nonneg_left (after_depth ht (lt_of_not_ge h)) (by norm_num))
        (by positivity) (by positivity)
      _ = 132 * (j:ℝ) * exp ((j:ℝ)/4) := by ring
      _ ≤ major j := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
        (le_self_pow₀ h1 (by decide : (13:ℕ) ≠ 0)) (by positivity) (by norm_num)) (by positivity)

theorem Column.mean_progression (hc : Column S t 1 n W (fun _ j => a + j)) (ht : 1 < t)
    (ha : W ∣ a) (hm : ∀ x ∈ S, (val a W x:ℝ) ≤ 2*exp t) (j : ℕ) (hj : 0 < j) :
    ∑ x ∈ S, (F A (val a W x + j):ℝ) ≤ major j * S.card := by
  by_cases h : (j:ℝ) ≤ exp t
  · have hg : Nat.gcd (a+j) W ∣ j :=
      (Nat.dvd_add_right ((Nat.gcd_dvd_right (a+j) W).trans ha)).mp (Nat.gcd_dvd_left _ _)
    have hb : Bounded S t (a+j) W := by
      intro x hx
      have he : val (a+j) W x = val a W x + j := by unfold val; omega
      rw [he,Nat.cast_add]
      exact ⟨by omega,by linarith [hm x hx]⟩
    have hval (x : ℕ) : val a W x + j = val (a+j) W x := by unfold val; omega
    simp_rw [hval]
    exact hc.mean_one A ht hj hg hb
  · have hsum : ∑ _x ∈ S, major j = major j * S.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [← hsum]
    refine sum_le_sum fun x hx => ((F_bound A _).2.trans (tau_le_self _)).trans ?_
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_add]
    refine le_trans ?_ (major_large hj)
    linarith [hm x hx,le_self_pow₀ h1 (by decide : (13:ℕ) ≠ 0)]
end
end E257.Sieve
end

/- Omega257 -/
section
namespace E257
open Finset
open scoped Classical
noncomputable section
def Ω (n : ℕ) := n.primeFactorsList.length

theorem Ω_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Ω (a*b) = Ω a + Ω b := by
  simpa only [Ω,List.length_append] using (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq

theorem Ω_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : Ω a ≤ Ω b :=
  (Nat.primeFactorsList_sublist_of_dvd h hb.ne').length_le

@[simp] theorem Ω_one : Ω 1 = 0 := by simp [Ω]

theorem Ω_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} (hp : ∀ i, 0 < f i) :
    Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi,Ω_mul (hp i) (prod_pos fun j _ => hp j),ih]

theorem Ω_square {n : ℕ} (hn : 0 < n) : Ω (n^2) = 2 * Ω n := by
  rw [sq,Ω_mul hn hn,two_mul]

theorem pow_Ω {n : ℕ} (hn : 0 < n) : 2^Ω n ≤ n := by
  have h : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → 2^l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hp
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hp p (by simp)).two_le (ih fun q hq => hp q (by simp [hq]))
  simpa only [Nat.prod_primeFactorsList hn.ne'] using! h n.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

theorem tau_pow {n : ℕ} (hn : 0 < n) : Sieve.tau n ≤ (2:ℝ)^Ω n := by
  have hl (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) : Sieve.tau l.prod ≤ (2:ℝ)^l.length := by
    induction l with
    | nil => simp [Sieve.tau]
    | cons p l ih =>
      have h1 : Sieve.tau p = 2 := by
        have h2 := hp p (by simp)
        simp [Sieve.tau,h2.divisors,h2.ne_one.symm]
      rw [List.length_cons,pow_succ',List.prod_cons]
      apply (Sieve.tau_mul _ _).trans
      rw [h1]
      exact mul_le_mul_of_nonneg_left (ih fun q hq => hp q (by simp [hq])) (by norm_num)
  simpa only [Nat.prod_primeFactorsList hn.ne'] using! hl n.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

namespace Box
variable {S : Finset ℕ} {K H m B R Λ k A s Δ C : ℕ}
theorem Selected.omega_added (h : Selected S K H m R A B Λ s k Δ C) :
    Ω (added S K m B Δ C) ≤ 800000 * number S K m ^ 2 := by
  rw [added,Ω_prod (f:=@factor S K m B Δ C) _ (fun i => pow_pos (h.slope_pos i) 2)]
  refine (sum_le_card_nsmul _ _ (800000 * number S K m) ?_).trans ?_
  · intro w _
    rw [factor,Ω_square (h.slope_pos _)]
    have h1 : Ω (slope B Δ C w) ≤ 400000 * number S K m := h.bank.length w
    omega
  · rw [card_univ,smul_eq_mul,number]
    exact le_of_eq (by ring)
end Box
end
end E257
end

/- Fiber257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ρ : Type*} [Fintype ρ] {S : Finset ℕ} {K H m B R Λ k A s Δ C : ℕ}

def patch (a : ℕ → ℕ) (k d l : ℕ) := if l = k then d else a l
def signature (a : ℕ → ℕ) (l : ℕ) (x : ℤ) := (patch a l 1,x)

def Few (K k : ℕ) (a : ρ → ℕ → ℕ) (h : ρ → ℕ → ℤ) :=
  ∀ l < k, ∀ j, 1 ≤ j → j ≤ K →
    (K+1)^8 * (univ.image (fun i => signature (a i) l (h i j))).card ≤ Fintype.card ρ

def newLab (a : ρ → ℕ → ℕ) (k B Δ C : ℕ) (i : ρ × Pick S K m) :=
  patch (a i.1) k (slope B Δ C i.2)
def newShift (h : ρ → ℕ → ℤ) (B Δ C : ℕ) (i : ρ × Pick S K m) (j : ℕ) :=
  shift B Δ C i.2 (h i.1 j)

theorem patch_comm (a : ℕ → ℕ) {l k : ℕ} (hne : l ≠ k) (b d : ℕ) :
    patch (patch a k b) l d = patch (patch a l d) k b := by
  funext i
  unfold patch
  split_ifs <;> first | rfl | omega

theorem Selected.few (sel : Selected S K H m R A B Λ s k Δ C)
    {a : ρ → ℕ → ℕ} {h : ρ → ℕ → ℤ}
    (hf : Few K k a h) (hr : ∀ i, Ready S K B R (h i)) :
    Few K (k+1) (ρ:=ρ × Pick S K m) (newLab a k B Δ C) (newShift h B Δ C) := by
  intro l hl j hj hj'
  let I := univ.image fun i : ρ × Pick S K m =>
    signature (newLab a k B Δ C i) l (newShift h B Δ C i j)
  change (K+1)^8 * I.card ≤ _
  rw [Fintype.card_prod]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl|rfl
  · let E := univ.image (fun i => signature (a i) l (h i j))
    let f (u : ((ℕ → ℕ) × ℤ) × Pick S K m) :=
      (patch u.1.1 k (slope B Δ C u.2),shift B Δ C u.2 u.1.2)
    have hs : I ⊆ (E ×ˢ univ).image f := by
      apply image_subset_iff.mpr
      rintro ⟨i,w⟩ _
      refine mem_image.mpr ⟨(signature (a i) l (h i j),w),
        mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ _⟩,?_⟩
      unfold f signature newLab newShift
      dsimp only
      rw [patch_comm _ hl.ne]
    have h1 := (card_le_card hs).trans card_image_le
    rw [card_product,card_univ] at h1
    refine (Nat.mul_le_mul_left _ h1).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hf l hl j hj hj')
  · let E (i : ρ) := univ.image (fun w : Pick S K m => shift B Δ C w (h i j))
    let f (i : ρ) (x : ℤ) := signature (a i) l x
    have hs : I ⊆ univ.biUnion (fun i => (E i).image (f i)) := by
      apply image_subset_iff.mpr
      rintro ⟨i,w⟩ _
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨shift B Δ C w (h i j),
        mem_image_of_mem _ (mem_univ w),?_⟩⟩
      unfold f signature newLab newShift
      dsimp only
      congr 1
      funext x
      by_cases hx : x = l <;> simp [patch,hx]
    have h1 := (card_le_card hs).trans card_biUnion_le
    refine (Nat.mul_le_mul_left _ h1).trans ?_
    rw [mul_sum]
    have h2 (i : ρ) (_ : i ∈ univ) : (K+1)^8 * ((E i).image (f i)).card ≤ number S K m :=
      (Nat.mul_le_mul_left _ card_image_le).trans (sel.early (hr i) hj hj')
    exact (sum_le_sum h2).trans (by rw [sum_const,card_univ,smul_eq_mul]; exact le_rfl)
end
end E257.Box
end

/- BaseProduct257 -/
section
namespace E257.CRT
open Finset
open scoped Classical
noncomputable section
variable {a L H R : ℕ}

def group (a L : ℕ) := (Icc 1 L).filter fun p => Nat.Prime p ∧ ¬p ∣ a+1
def base (a L : ℕ) := a * (∏ p ∈ group a L, p)
def depth (R H : ℕ) := (R+2)*(H+H+1)+1
def initial (a L R H : ℕ) := (base a L)^(depth R H) * (a+1)^(depth R H)

theorem base_pos (ha : 0 < a) (L : ℕ) : 0 < base a L :=
  Nat.mul_pos ha (prod_pos fun _ hp => (mem_filter.mp hp).2.1.pos)

theorem base_cop (a L : ℕ) : Nat.Coprime (base a L) (a+1) := by
  apply Nat.Coprime.mul_left
  · rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
  · apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨_,hp,hd⟩ := mem_filter.mp hp
    exact hp.coprime_iff_not_dvd.mpr hd

theorem base_all (a L R H p : ℕ) (hp : Nat.Prime p) (h : p ≤ L) : p ∣ initial a L R H := by
  have hd : depth R H ≠ 0 := by unfold depth; omega
  by_cases h1 : p ∣ a+1
  · exact ((h1.trans (dvd_pow_self _ hd))).trans (dvd_mul_left _ _)
  have hg : p ∈ group a L := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h⟩,hp,h1⟩
  have hb : p ∣ base a L := (dvd_prod_of_mem (fun x : ℕ => x) hg).trans (dvd_mul_left _ _)
  exact (hb.trans (dvd_pow_self _ hd)).trans (dvd_mul_right _ _)

theorem base_upper (ha : a ≤ L) (R H : ℕ) :
    initial a L R H ≤ (L+1)^((L+2)*depth R H) := by
  have h1 : (∏ p ∈ group a L, p) ≤ (L+1)^L := by
    calc
      _ ≤ ∏ _p ∈ group a L, (L+1) := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp =>
        ((mem_Icc.mp (mem_filter.mp hp).1).2.trans (Nat.le_succ L)))
      _ ≤ _ := by
        rw [prod_const]
        refine Nat.pow_le_pow_right (by omega) ?_
        simpa only [Nat.card_Icc,Nat.add_sub_cancel] using!
          (card_filter_le (Icc 1 L) (fun p => Nat.Prime p ∧ ¬p ∣ a+1))
  rw [initial,← mul_pow,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ,pow_succ']
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) (by omega)

theorem base_lower (ha : 0 < a) (L R H : ℕ) :
    H < initial a L R H := by
  have h1 : H ≤ depth R H := by unfold depth; nlinarith
  have h2 := Nat.pow_le_pow_left (show 2 ≤ a+1 by omega) (depth R H)
  exact (h1.trans_lt Nat.lt_two_pow_self).trans_le (h2.trans
    (Nat.le_mul_of_pos_left _ (pow_pos (base_pos ha _) _)))

theorem base_dvd (a L R H : ℕ) : a ∣ (base a L)^(depth R H) :=
  (dvd_mul_right a _).trans (dvd_pow_self _ (by unfold depth; omega))
end
end E257.CRT
end

/- BaseClass257 -/
section
namespace E257.CRT
open Finset
noncomputable section
variable {a L H R k n : ℕ}

def linear (R k j : ℕ) := (R+2)*(k+j+1)

structure First (a R k H W n : ℕ) : Prop where
  signal : Nat.gcd (n+k) W = a
  early : ∀ j ≤ H, Spare W (Nat.gcd (n+j) W)
  growth : ∀ j, Nat.gcd (n+j) W ≤ (linear R k j)^2

theorem first_of_congruences (ha : 0 < a) (har : a ≤ R) (hk : k ≤ H)
    (h1 : (a+1)*(n+k) ≡ a [MOD (base a L)^(depth R H)])
    (h2 : (a+2)*(n+k) ≡ a [MOD (a+1)^(depth R H)]) :
    First a R k H (initial a L R H) n := by
  let W := (base a L)^(depth R H)
  let V := (a+1)^(depth R H)
  have hc : Nat.Coprime W V := ((base_cop a L).pow_left _).pow_right _
  have hv : Nat.Coprime (a+2) V := by
    apply Nat.Coprime.pow_right
    rw [show a+2 = (a+1)+1 from rfl,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have hw : Nat.Coprime (a+1) W := (base_cop a L).symm.pow_right _
  have h1' (j : ℕ) : Nat.gcd (n+j) W ≤ linear R k j := by
    refine (gcd_control ha (by omega) h1 j).trans ?_
    unfold linear
    nlinarith
  have h2' (j : ℕ) : Nat.gcd (n+j) V ≤ linear R k j := by
    refine (gcd_control ha (by omega) h2 j).trans ?_
    unfold linear
    nlinarith
  constructor
  · have hw' : Nat.gcd (n+k) W = Nat.gcd a W :=
      (hw.gcd_mul_left_cancel _).symm.trans h1.gcd_eq
    have hv' : Nat.gcd (n+k) V = Nat.gcd a V :=
      (hv.gcd_mul_left_cancel _).symm.trans h2.gcd_eq
    change Nat.gcd (n+k) (W*V) = _
    rw [hc.gcd_mul,hw',hv',← hc.gcd_mul,Nat.gcd_eq_left ((base_dvd a L R H).trans
      (dvd_mul_right _ _))]
  · intro j hj
    have h3 : linear R k j < 2^(depth R H) := by
      refine lt_trans ?_ Nat.lt_two_pow_self
      unfold linear depth
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
    change Spare (W*V) _
    rw [show initial a L R H = W*V from rfl,hc.gcd_mul]
    exact (Spare.power (Nat.gcd_dvd_right _ _) ((h1' j).trans_lt h3) (base_pos ha L)).mul
      (Spare.power (Nat.gcd_dvd_right _ _) ((h2' j).trans_lt h3) (Nat.succ_pos a))
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  · intro j
    change Nat.gcd (n+j) (W*V) ≤ _
    rw [hc.gcd_mul,sq]
    exact Nat.mul_le_mul (h1' j) (h2' j)

/-- The two groups have denominators a+1 and a+2. Each exceeds a, so both
    linear factors are nonzero at every integer depth. -/
theorem small_primes (ha : 0 < a) (har : a ≤ R) (hk : k ≤ H) (hL : a ≤ L) :
    ∃ W r : ℕ, H < W ∧ W ≤ (L+1)^((L+2)*depth R H) ∧
      (∀ p : ℕ, p.Prime → p ≤ L → p ∣ W) ∧
      ∀ n : ℕ, n ≡ r [MOD W] → First a R k H W n := by
  let W := (base a L)^(depth R H)
  let V := (a+1)^(depth R H)
  have hc : Nat.Coprime W V := ((base_cop a L).pow_left _).pow_right _
  have hv : Nat.Coprime V (a+2) := by
    apply Nat.Coprime.pow_left
    rw [show a+2 = (a+1)+1 from rfl,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨x,hx⟩ := solve (pow_pos (base_pos ha L) (depth R H))
    ((base_cop a L).pow_left _) a k
  obtain ⟨y,hy⟩ := solve (pow_pos (Nat.succ_pos a) (depth R H)) hv a k
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hc x y
  refine ⟨initial a L R H,r,base_lower ha _ _ _,base_upper hL _ _,base_all a L R H,?_⟩
  intro n hn
  have hn1 := (hn.of_dvd (dvd_mul_right W V)).trans hr
  have hn2 := (hn.of_dvd (dvd_mul_left V W)).trans hr'
  exact first_of_congruences ha har hk (((hn1.add_right _).mul_left _).trans hx)
    (((hn2.add_right _).mul_left _).trans hy)
end
end E257.CRT
end

/- Track257 -/
section
namespace E257.Box
open Finset CRT
open scoped Classical
noncomputable section

def speed (a : ℕ → ℕ) (k : ℕ) := ∏ l ∈ range k, a l

structure Track (K H k W r : ℕ) (small a : ℕ → ℕ) (h : ℕ → ℤ) : Prop where
  speed_dvd : speed a k ∣ W
  independent : ∀ l < k, ∀ i < k, l ≠ i → (a l).Coprime (a i)
  affine : ∀ j : ℕ, h j = h 0 + (speed a k:ℤ)*j
  exactGcd : ∀ j : ℕ, 1 ≤ j → j ≤ H → ∀ y : ℕ, At r W y (h j) →
    Spare W (Nat.gcd y W) ∧ ∃ q : ℕ, Nat.gcd y W = speed a k*q ∧
      q.Coprime (speed a k) ∧ (K+1 ≤ j → q = small j)

variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C y r r' : ℕ} {a small : ℕ → ℕ} {f : ℕ → ℤ}

theorem speed_step (a : ℕ → ℕ) (k b : ℕ) :
    speed (patch a k b) (k+1) = speed a k * b := by
  rw [speed,prod_range_succ]
  congr 1
  · exact prod_congr rfl (fun i hi => if_neg (mem_range.mp hi).ne)
  · simp [patch]

theorem lab_dvd {l : ℕ} (hl : l < k) (a : ℕ → ℕ) : a l ∣ speed a k :=
  dvd_prod_of_mem _ (mem_range.mpr hl)

theorem track_zero {b : ℕ} (h : First b R (K+1) H Δ r) :
    Track K H 0 Δ r (fun j => Nat.gcd (r+j) Δ) (fun _ => 1) (fun j => j) := by
  refine ⟨by simp [speed],by simp,by simp [speed],?_⟩
  intro j _ hj y hy
  have h0 : At r Δ (r+j) j := by unfold At; rw [Nat.cast_add]
  have h1 := hy.same h0
  rw [h1]
  exact ⟨h.early _ hj,_,by simp [speed],by simp [speed],fun _ => rfl⟩

theorem Track.next (t : Track K H k Δ r small a f)
    (sel : Selected S K H m R A B Λ s k Δ C) (hc : Classes S K m B Δ C r r')
    (hr : Ready S K B R f) (w : Pick S K m) :
    Track K H (k+1) (modulus S K m B Δ C) r' small
      (patch a k (slope B Δ C w)) (fun j => shift B Δ C w (f j)) := by
  let d := slope B Δ C w
  let V := added S K m B Δ C
  have hold : Nat.Coprime Δ V := old_cop _ _ _ _ _ _
  have hd : d ∣ V := divides_added _ _ _ w
  have hco (l) (hl : l < k) : Nat.Coprime (a l) d :=
    (hold.of_dvd_left ((lab_dvd hl a).trans t.speed_dvd)).of_dvd_right hd
  constructor
  · rw [speed_step]
    exact Nat.mul_dvd_mul t.speed_dvd hd
  · intro l hl i hi hn
    unfold patch
    split_ifs with he he' he'
    · omega
    · subst l; exact (hco i (by omega)).symm
    · subst i; exact hco l (by omega)
    · exact t.independent l (by omega) i (by omega) hn
  · intro j
    rw [speed_step]
    unfold shift
    rw [t.affine j,Nat.cast_mul]
    ring
  · intro j hj hj' y hy
    have hy' := hc.previous hy
    obtain ⟨h₁,q,hq,hcop,hq'⟩ := t.exactGcd j hj hj' y hy'
    obtain ⟨h₂,e,he,hce,hed,he'⟩ := sel.gcd_stage hc hr hj hj' hy
    have hg : q ∣ Δ := (dvd_mul_left _ _).trans (hq ▸ Nat.gcd_dvd_right y Δ)
    have h3 : Nat.Coprime q d := (hold.of_dvd_left hg).of_dvd_right hd
    have h4 : Nat.Coprime e (speed a k) := (hold.symm.of_dvd_left hed).of_dvd_right t.speed_dvd
    rw [speed_step]
    change Spare (Δ*V) (Nat.gcd y (Δ*V)) ∧ ∃ q, Nat.gcd y (Δ*V) = _ ∧ _
    rw [hold.gcd_mul]
    refine ⟨h₁.mul h₂ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),q*e,?_,
      (hcop.mul_right h3).mul_left (h4.mul_right hce),fun hK => ?_⟩
    · rw [hq,he]; ring
    · rw [he' hK,mul_one,hq' hK]
end
end E257.Box
end

/- Tower257 -/
section
namespace E257.Box
open Finset Real CRT
open scoped Classical
noncomputable section

/-- Scalar data for a finite iteration. k counts fully completed levels. -/
structure Plan (K H s Λ W₀ : ℕ) where
  amin : 1 < Λ
  minK : 2 ≤ K
  minH : K+1 ≤ H
  high : 8*(K+H+1) ≤ Λ
  slots : places K ≤ Λ
  M : ℕ
  pos : 0 < M
  small : ∀ p : ℕ, p.Prime → p ≤ 2*M → p ∣ W₀
  radii : ℕ → ℕ
  widths : ℕ → ℕ
  caps : ℕ → ℕ
  init : W₀ ≤ caps 0
  floor : ∀ k ≤ s, Λ ≤ caps k
  room : ∀ k ≤ s, ∀ S : Finset ℕ, Fintype.card ↥S+1 ≤ (Branch.mono 1 k).card →
    Room S K H (widths k) (radii k) Λ
  size : ∀ k < s, ∀ S : Finset ℕ, Fintype.card ↥S+1 ≤ (Branch.mono 1 k).card →
    number S K (widths k) ≤ M
  radial : ∀ k < s, ∀ d : ℕ, d+1 ≤ (Branch.mono 1 k).card →
    nextRadius K (widths k) d (radii k) ≤ radii (k+1)
  scale : ∀ k < s, ∀ n, 0 < n → n ≤ M → enlarge (caps k) s n ≤ caps (k+1)
  admiss : ∀ A ≥ Λ, ∀ n, 0 < n → n ≤ M →
    1 < log (heightAt A s n) ∧ Sieve.Room (log (heightAt A s n)) n
      (Sieve.depth (log (heightAt A s n)))

variable {K H s Λ W₀ r₀ k : ℕ}

structure Tower (K H k W₀ r₀ : ℕ) where
  Idx : Type
  [inst : Fintype Idx]
  pos : 0 < Fintype.card Idx
  W : ℕ
  r : ℕ
  lab : Idx → ℕ → ℕ
  h : Idx → ℕ → ℤ
  modpos : 0 < W
  growth : ∃ Y : ℕ, W = W₀*Y ∧ W₀.Coprime Y ∧ Ω Y ≤ 800000*k*(Fintype.card Idx)^2
  prev : ∀ i j y, At r W y (h i j) → At r₀ W₀ y j
  track : ∀ i, Track K H k W r (fun j => Nat.gcd (r₀+j) W₀) (lab i) (h i)
  unique : ∀ i i' j j', K+1 ≤ j → j ≤ H → 1 ≤ j' → j' ≤ H →
    h i j = h i' j' → i = i' ∧ j = j'
  few : Few K k lab h
attribute [instance] Tower.inst

theorem Tower.base {a R : ℕ} (h : First a R (K+1) H W₀ r₀) (hw : 0 < W₀) :
    ∃ t : Tower K H 0 W₀ r₀, t.W = W₀ ∧ Fintype.card t.Idx = 1 ∧
      ∀ i j, t.h i j = j := by
  let t : Tower K H 0 W₀ r₀ :=
    { Idx := Unit, pos := by simp, W := W₀, r := r₀, lab := fun _ _ => 1,
      h := fun _ j => j, modpos := hw
      growth := ⟨1,by simp⟩
      prev := fun _ _ _ h => h
      track := fun _ => track_zero h
      unique := fun i i' j j' _ _ _ _ he => ⟨Subsingleton.elim _ _,by exact_mod_cast he⟩
      few := by intro l hl; omega }
  exact ⟨t,rfl,by simp [t],fun _ _ => rfl⟩

theorem Tower.prev_dvd (t : Tower K H k W₀ r₀) : W₀ ∣ t.W := by
  obtain ⟨Y,hY,_⟩ := t.growth
  exact ⟨Y,hY⟩

theorem Tower.omega_step (t : Tower K H k W₀ r₀)
    {m B R A C : ℕ} {S : Finset ℕ} (sel : Selected S K H m R A B Λ s k t.W C) :
    let W := modulus S K m B t.W C
    ∃ Y : ℕ, W = W₀*Y ∧ W₀.Coprime Y ∧
      Ω Y ≤ 800000*(k+1)*(Fintype.card (t.Idx × Pick S K m))^2 := by
  obtain ⟨Y,hy,hco,hb⟩ := t.growth
  let V := added S K m B t.W C
  have hp : 0 < Y := Nat.pos_of_dvd_of_pos (hy ▸ dvd_mul_left _ _) t.modpos
  have hv : W₀.Coprime V := (old_cop S K m B t.W C).of_dvd_left t.prev_dvd
  refine ⟨Y*V,?_,hco.mul_right hv,?_⟩
  · change t.W*V = _
    rw [hy,mul_assoc]
  rw [Ω_mul hp sel.added_pos,Fintype.card_prod]
  let N := Fintype.card t.Idx
  let n := number S K m
  have h1 : N ≤ N*n := Nat.le_mul_of_pos_right _ (number_pos S K m)
  have h2 : n ≤ N*n := Nat.le_mul_of_pos_left _ t.pos
  refine (Nat.add_le_add hb sel.omega_added).trans ?_
  change 800000*k*N^2+800000*n^2 ≤ 800000*(k+1)*(N*n)^2
  linarith [Nat.mul_le_mul_left (800000*k) (Nat.pow_le_pow_left h1 2),
    Nat.pow_le_pow_left h2 2]
end
end E257.Box
end

/- Iterate257 -/
section
namespace E257.Box
open Finset Real CRT
open scoped Classical
noncomputable section
variable {K H s Λ W₀ r₀ k A A' B m R C : ℕ} {S : Finset ℕ}

theorem Frame.relax (hf : Frame s Λ k A B S) (h : A ≤ A') : Frame s Λ k A' B S := by
  obtain ⟨a,d,b,hh,hs⟩ := hf.codes
  refine ⟨hf.positive,hf.max.trans h,hf.lesser,a,d,b,?_,hs⟩
  exact {hh with
    alpha := fun i hi => ⟨(hh.alpha i hi).1,(hh.alpha i hi).2.trans h⟩
    delta := fun i hi => ⟨(hh.delta i hi).1,(hh.delta i hi).2.trans h⟩}

theorem Ready.relax {f : ℕ → ℤ} {R' : ℕ} (hr : Ready S K B R f) (h : R ≤ R') :
    Ready S K B R' f :=
  ⟨hr.affine,fun j hj hj' => (hr.early j hj hj').mono h⟩

theorem Tower.append (t : Tower K H k W₀ r₀) (hr : ∀ i, Ready S K B R (t.h i))
    (sel : Selected S K H m R A B Λ s k t.W C) :
    ∃ u : Tower K H (k+1) W₀ r₀, u.W = modulus S K m B t.W C ∧
      Fintype.card u.Idx = Fintype.card t.Idx * number S K m ∧
      ∀ i, Ready (advance S B (offset t.W C) t.W) K (offset t.W C * B)
        (nextRadius K m (Fintype.card ↥S) R) (u.h i) := by
  obtain ⟨r',hc⟩ := sel.classes t.r
  let u : Tower K H (k+1) W₀ r₀ :=
    { Idx := t.Idx × Pick S K m
      pos := by rw [Fintype.card_prod]; exact Nat.mul_pos t.pos (number_pos S K m)
      W := modulus S K m B t.W C
      r := r'
      lab := newLab t.lab k B t.W C
      h := newShift t.h B t.W C
      modpos := sel.modulus_pos
      growth := t.omega_step sel
      prev := fun i j y hy => t.prev i.1 j y (hc.previous (w:=i.2) hy)
      track := fun i => (t.track i.1).next sel hc (hr i.1) i.2
      unique := by
        intro i i' j j' hj hJ hj' hJ' he
        obtain ⟨he1,he2⟩ := sel.distinct (hr i.1) (hr i'.1) hj hJ hj' hJ'
          (w:=i.2) (w':=i'.2) he
        obtain ⟨he3,he4⟩ := t.unique _ _ _ _ hj hJ hj' hJ' he1
        exact ⟨Prod.ext he3 he2,he4⟩
      few := sel.few t.few hr }
  exact ⟨u,rfl,Fintype.card_prod _ _,fun i => sel.next (hr i.1) i.2⟩

theorem Plan.sized (p : Plan K H s Λ W₀) (hk : k ≤ s) (hf : Frame s Λ k (p.caps k) B S) :
    Sized S K H (p.widths k) (p.radii k) (p.caps k) B Λ :=
  ⟨hf.basis hk,p.room k hk S hf.count,p.high.trans (p.floor k hk),p.floor k hk,
    p.slots.trans (p.floor k hk),hf.max⟩

theorem Plan.iterate (p : Plan K H s Λ W₀) {a R₀ : ℕ}
    (h : First a R₀ (K+1) H W₀ r₀) (hw : 0 < W₀) (hk : k ≤ s) :
    ∃ (t : Tower K H k W₀ r₀) (S : Finset ℕ) (B : ℕ),
      t.W ≤ p.caps k ∧ Fintype.card t.Idx ≤ p.M^k ∧
      Frame s Λ k (p.caps k) B S ∧ ∀ i, Ready S K B (p.radii k) (t.h i) := by
  induction k with
  | zero =>
    obtain ⟨t,hW,hN,hh⟩ := Tower.base h hw
    refine ⟨t,∅,1,hW.symm ▸ p.init,by rw [hN,pow_zero],
      first_frame p.amin (hw.trans_le p.init) _,fun i => ?_⟩
    rw [show t.h i = (fun j : ℕ => (j:ℤ)) from funext (hh i)]
    exact start_ready _ _
  | succ k ih =>
    obtain ⟨t,S,B,hw',hN,hf,hr⟩ := ih (by omega)
    have hn := number_pos S K (p.widths k)
    have hsize := p.size k hk S hf.count
    obtain ⟨ht,hroom⟩ := p.admiss _ (p.floor k (by omega)) _ hn hsize
    have hsmall (q : ℕ) (hq : q.Prime) (hle : q ≤ 2*number S K (p.widths k)) : q ∣ t.W :=
      (p.small q hq (hle.trans (Nat.mul_le_mul_left _ hsize))).trans t.prev_dvd
    obtain ⟨C,sel⟩ := choose_stage (p.sized (by omega) hf) hf hk p.minK
      t.modpos hw' ht hroom hsmall
    obtain ⟨u,hWu,hNu,hru⟩ := t.append hr sel
    obtain ⟨_,_,hf',hmod⟩ := sel.growth
    have hcap := p.scale k hk _ hn hsize
    exact ⟨u,_,_,hWu.le.trans (hmod.trans hcap),
      hNu.le.trans ((Nat.mul_le_mul hN hsize).trans_eq (pow_succ _ _).symm),
      hf'.relax hcap,fun i => (hru i).relax (p.radial k hk _ hf.count)⟩

theorem Plan.terminal (p : Plan K H s Λ W₀) {a R₀ : ℕ}
    (h : First a R₀ (K+1) H W₀ r₀) (hw : 0 < W₀) :
    ∃ t : Tower K H s W₀ r₀, t.W ≤ p.caps s ∧ Fintype.card t.Idx ≤ p.M^s ∧
      ∀ i j, 1 ≤ j → j ≤ H → (t.h i j).natAbs ≤ p.caps s ^ 3 := by
  obtain ⟨t,_,_,hW,hN,hf,hr⟩ := p.iterate h hw (le_refl s)
  exact ⟨t,hW,hN,fun i _ hj hj' => ((p.sized le_rfl hf).shift p.minK (hr i) hj hj').abs⟩
end
end E257.Box
end

/- Envelope257 -/
section
namespace E257.Box
open Finset
noncomputable section

def Under (X a y : ℕ) := y ≤ X^a
variable {X a b x y : ℕ}

theorem Under.one (h : x ≤ X) : Under X 1 x := by simpa [Under] using h
theorem Under.mul (hx : Under X a x) (hy : Under X b y) : Under X (a+b) (x*y) := by
  unfold Under; rw [pow_add]; exact Nat.mul_le_mul hx hy
theorem Under.mono (hx : Under X a x) (hX : 1 ≤ X) (h : a ≤ b) : Under X b x :=
  le_trans hx (Nat.pow_le_pow_right hX h)
theorem Under.add (hx : Under X a x) (hy : Under X a y) (hX : 2 ≤ X) :
    Under X (a+1) (x+y) := by
  unfold Under; rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hX)
theorem Under.pow (hx : Under X a x) (b : ℕ) : Under X (a*b) (x^b) := by
  unfold Under; rw [pow_mul]; exact Nat.pow_le_pow_left hx b

def stepExp (K : ℕ) := 100*(places K+1)
def rad (K k : ℕ) := K^(stepExp K^k)
def width (K k : ℕ) := 4*K*rad K k
def bound (K s D : ℕ) := rad K (s+1)^D
def expand (s M : ℕ) := charge s M * (20*(M+1))
def cap (Λ W s M k : ℕ) := (Λ*W)^(expand s M ^ k)

variable {K k s D d : ℕ}

theorem rad_ge (_hK : 1000 ≤ K) (k : ℕ) : K ≤ rad K k :=
  Nat.le_self_pow (by unfold stepExp; positivity) _

theorem rad_mono (hK : 1000 ≤ K) (h : k ≤ s) : rad K k ≤ rad K s :=
  Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by unfold stepExp; positivity) h)

theorem rad_eq (K k : ℕ) : rad K (k+1) = rad K k ^ stepExp K := by
  rw [rad,pow_succ,pow_mul]; rfl

theorem rad_width (hK : 1000 ≤ K) (k : ℕ) :
    Under (rad K k) 3 (width K k) ∧ Under (rad K k) 4 (width K k + 1) := by
  have h := rad_ge hK k
  have h3 : Under (rad K k) 3 (width K k) :=
    ((Under.one (by omega : 4 ≤ rad K k)).mul (Under.one h)).mul (Under.one le_rfl)
  exact ⟨h3,h3.add ((Under.one (by omega : 1 ≤ rad K k)).mono
    (by omega) (by decide)) (by omega)⟩

theorem rad_digit (hK : 1000 ≤ K) (k : ℕ) :
    Under (rad K k) 9 (Q K (width K k)) ∧
    Under (rad K k) 7 (digitBound K (width K k)) := by
  have h := rad_ge hK k
  have h1 := (Under.one h).add (Under.one (by omega : 1 ≤ rad K k)) (by omega)
  have h2 := (rad_width hK k).2
  exact ⟨((Under.one (hK.trans h)).mul (h1.pow 2)).mul h2,
    ((Under.one (by omega : 10 ≤ rad K k)).mul h1).mul h2⟩

theorem rad_next (hK : 1000 ≤ K) (hL : places K ≤ K) (hd : d+1 ≤ K) (k : ℕ) :
    nextRadius K (width K k) d (rad K k) ≤ rad K (k+1) := by
  have h := rad_ge hK k
  obtain ⟨hQ,hb⟩ := rad_digit hK k
  have h1 := Under.one (hd.trans h)
  have ht : Under (rad K k) 16 (termBound K (width K k) d) :=
    h1.mul (h1.mul (hb.mul hb))
  have hr := (Under.one (hL.trans h)).mul ((hQ.pow (places K)).mul ht)
  have hd' := (Under.one (by omega : d ≤ rad K k)).mul (Under.one (le_refl (rad K k)))
  rw [rad_eq]
  exact (((hd'.mono (by omega) (by omega)).add hr (by omega)).mono
    (by omega) (by unfold stepExp; omega) : Under _ (stepExp K) _)

theorem rad_number (S : Finset ℕ) (hK : 1000 ≤ K) (hk : k ≤ s)
    (hd : Fintype.card ↥S+1 ≤ D) :
    number S K (width K k) ≤ bound K s D := by
  rw [number,Fintype.card_coe,bound,rad_eq,← pow_mul]
  refine (strings_count _ _ _).2.trans ?_
  have h := rad_ge hK k
  have h2 := Under.one (by omega : 2 ≤ rad K k)
  have h1 := Under.one (by omega : 1 ≤ rad K k)
  have ht := ((Under.one (by omega : 4 ≤ rad K k)).mul (Under.one h)).add
    (h2.mono (by omega) (by decide : 1 ≤ 1+1)) (by omega)
  have hm := (h2.mul (rad_width hK k).1).add
    (h1.mono (by omega) (by decide : 1 ≤ 1+3)) (by omega)
  have hh := (ht.mul (hm.pow (Fintype.card ↥S))).pow (places K)
  refine le_trans hh ?_
  refine (Nat.pow_le_pow_left (rad_mono hK hk) _).trans
    (Nat.pow_le_pow_right (by have := rad_ge hK s; omega) ?_)
  unfold stepExp
  nlinarith [Nat.mul_le_mul_right (places K) hd]
end
end E257.Box
end


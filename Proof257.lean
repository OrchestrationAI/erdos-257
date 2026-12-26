module

public import Proof257Part3

@[expose] public section

/- UniformCost257 -/
section
namespace E257.Finish.World
open Finset Real Grid Sieve
open scoped Classical
noncomputable section
variable {K H : ℕ} {P : Scale} (w : World K H P)
include w

theorem event {z : ℝ} (hz : P.Z^2 ≤ z) :
    P.Z * badCost P.banned z (√(3*P.X)) (exp (-3*log P.X/4)) ≤ 30 := by
  have hp : 0 < P.Z := by linarith [w.Z1]
  have hz0 : 0 < z := (pow_pos hp 2).trans_le hz
  have hZ : P.Z ≤ z := by nlinarith [w.Z1]
  have h1 : P.Z * (16/z) ≤ 16 := by
    rw [← mul_div_assoc,div_le_iff₀ hz0]
    linarith
  have h2 : P.Z * (√(3*P.X)*exp (-3*log P.X/4)) ≤ 2 := by
    have he : √P.X = exp (log P.X/2) := by
      rw [← Real.sqrt_sq (exp_pos (log P.X/2)).le,sq,← exp_add,add_halves,exp_log w.xpos]
    rw [sqrt_mul (by norm_num),he,w.shape,mul_assoc,mul_left_comm,← exp_add,← exp_add]
    have h : exp (log P.X/P.U+(log P.X/2+-3*log P.X/4)) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith [w.small,w.logbig])
    exact (mul_le_of_le_one_right (sqrt_nonneg _) h).trans (sqrt_le_iff.mpr (by norm_num))
  have h3 : P.Z * P.Z * (8/z) ≤ 8 := by
    rw [← mul_div_assoc,div_le_iff₀ hz0]
    rw [sq] at hz
    linarith
  have h4 : P.Z * P.Z * exp (-3*log P.X/4) ≤ 1 := by
    rw [w.shape,← exp_add,← exp_add]
    exact exp_le_one_iff.mpr (by linarith [w.small,w.logbig])
  unfold badCost
  rw [mul_add,mul_add,← mul_assoc]
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w.banned hp.le)
    (show 0 ≤ 8/z+exp (-3*log P.X/4) by positivity)
  rw [mul_add (P.Z * P.Z)] at h5
  linarith

variable {A : Set ℕ} {R t₀ t : ℕ} {a : ℝ} (g : Grid A P K H R t₀ t a)
theorem limit_bound (hc : 3*cutSize g.N K ≤ H) : P.Z^2 ≤ g.limit := by
  have h1 : 3*(cutSize g.N K:ℝ) ≤ P.U :=
    (by exact_mod_cast hc : 3*(cutSize g.N K:ℝ) ≤ H).trans w.height
  have h2 := Draw.cut_pos g
  rw [w.shape,← exp_nat_mul,limit,exp_le_exp,← mul_div_assoc,
    div_le_div_iff₀ w.upos h2]
  push_cast
  nlinarith [w.logbig,mul_le_mul_of_nonneg_left h1 (by linarith [w.logbig] : 0 ≤ log P.X)]

theorem price (hc : 3*cutSize g.N K ≤ H) (hn : 60*g.N*(K+1) ≤ H) :
    (g.N:ℝ)*(K+1)*g.cost ≤ 1/2 := by
  have h1 : 60*(g.N:ℝ)*(K+1) ≤ P.Z :=
    (by exact_mod_cast hn : 60*(g.N:ℝ)*(K+1) ≤ H).trans (w.height.trans w.UZ)
  have hl := w.limit_bound g hc
  have hp : 0 < g.limit := exp_pos _
  have h2 : 0 ≤ g.cost := by unfold Grid.cost badCost; positivity
  have he : P.Z*g.cost ≤ 30 := w.event hl
  linarith [mul_le_mul_of_nonneg_right h1 h2]

theorem small_mod (g : Grid A P K H R t₀ t a) :
    3*g.W*exp (98*log P.X/100) ≤ P.X := by
  have h1 : (g.W:ℝ) ≤ exp ((H:ℝ)^14)*exp (log P.X/300) := by
    rw [Grid.W,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul g.tab.modsize g.seed.bound (by positivity) (exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (show 3 ≤ exp 2 by linarith [add_one_le_exp 2]) h1 (by positivity) (exp_pos _).le)
    (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,← exp_add,← le_log_iff_exp_le w.xpos]
  linarith [w.room,w.big,w.width]

end
end E257.Finish.World
end

/- CloseGrid257 -/
section
namespace E257.Finish
open Finset Real Grid Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t D : ℕ} {a E : ℝ}

theorem safe (w : World K H P) (r : Rates b K R t₀ t H E P.U)
    (g : Grid A P K H R t₀ t a) (he : E = exp ((K:ℝ)^a)) : Safe g ∧ Delay g := by
  have hn : (g.N:ℝ) ≤ E := he ▸ g.tab.rows
  obtain ⟨hd,hb,hc,hp⟩ := r.numeric hn w.stage
  have ht := r.ready.use (log P.X) (by linarith [w.height,w.room,w.big])
  have hZ := (le_self_pow₀ w.Z1 (by decide : 2 ≠ 0)).trans (w.limit_bound g hc)
  have hk : (K:ℝ)+1 ≤ H := by exact_mod_cast w.early
  refine ⟨⟨⟨w.large,w.small_mod g,w.shift.trans w.Zroot,ht.2 g.N g.npos (r.nH hn),ht.1⟩,
    hk.trans (w.height.trans (w.UZ.trans w.Zroot)),by have := w.depth; omega,
    hZ,w.price g hc hp, (Nat.cast_le.mpr hb).trans w.height⟩,⟨hd,w.depth⟩⟩

theorem close_grid (w : World K H P) (r : Rates b K R t₀ t H E P.U)
    (he : E = exp ((K:ℝ)^a)) (hb : 2 ≤ b) (hs : 0 < P.s)
    (hc : (D:ℝ)*(R*(P.U+1)^P.s+√(t:ℝ)) ≤ exp ((K:ℝ)/8))
    (ht : ∀ y ∈ Icc 1 R, Nonempty (Tables K H P.s R y a))
    (hv : ∃ y ∈ Icc 1 R, ∃ v, Pool.Seed A P R t₀ t y v)
    (hn : ¬Witness A P) : Nonempty (Trials A b D P K) := by
  obtain ⟨y,hy,v,hv⟩ := hv
  obtain ⟨tab⟩ := ht y hy
  let g : Grid A P K H R t₀ t a := ⟨y,v,tab,hv,w.shift,w.tiny⟩
  obtain ⟨hx,hd⟩ := safe w r g he
  exact trials hb hs r.t1 hd hx hn (r.row_price (he ▸ tab.rows)) hc
end
end E257.Finish
end

/- PoolWindow257 -/
section
namespace E257.Finish
open Finset Real Filter Grid Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t D : ℕ} {η E : ℝ}

theorem pool_size {T L : ℝ} (hL : 4 ≤ L) (he : T = L*(1000*t)) :
    (3*exp L)^(2*t) ≤ exp (T/300) := by
  rw [← log_le_iff_le_exp (by positivity),log_pow,log_mul (by norm_num) (exp_pos _).ne',
    log_exp,he]
  push_cast
  have h : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) t)]

theorem pool_window (w : World K H P) (r : Rates b K R t₀ t H E P.U)
    (hη : 0 < η) (hz : 4000 ≤ η*t) :
    ∃ M : ℝ, 1 < M ∧ E ≤ M ∧ P.Z ≤ M^(η/3) ∧ (t:ℝ) ≤ M^(η/4) ∧
      (3*M)^(2*t) ≤ exp (log P.X/300) := by
  have ht : (1:ℝ) < t := by exact_mod_cast r.t1
  have hu := w.upos
  let L := log P.X/(1000*t)
  have he : log P.X = L*(1000*t) := (div_mul_cancel₀ _ (by positivity)).symm
  have hL : P.U ≤ L := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 1000*t)).mpr
    refine le_trans ?_ w.power
    calc
      _ ≤ P.U*(P.U*P.U) := by
        have h := r.tU
        have h' : 1000 ≤ P.U := by linarith [r.high]
        gcongr
      _ = P.U^3 := by ring
      _ ≤ P.U^8 := pow_le_pow_right₀ (by linarith [r.high]) (by decide)
  have hL0 : 0 < L := hu.trans_le hL
  have h1 : (t:ℝ)^2 ≤ P.U := by
    exact (pow_le_pow_right₀ ht.le (by decide : 2 ≤ 20)).trans
      ((by exact_mod_cast r.second : (t:ℝ)^20 ≤ H).trans r.HU)
  have h2 : 4000*t ≤ η*P.U := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hη.le,mul_le_mul_of_nonneg_right hz (by positivity)]
  refine ⟨exp L,one_lt_exp_iff.mpr hL0,
    (r.Et.trans r.tU).trans (hL.trans (by linarith [add_one_le_exp L])),?_,?_,
    pool_size (by linarith [w.big]) he⟩
  · rw [w.shape,Real.rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp,div_le_iff₀ hu,he]
    linarith [mul_le_mul_of_nonneg_left h2 hL0.le,
      show 0 ≤ L*t by positivity]
  · rw [Real.rpow_def_of_pos (exp_pos _),log_exp]
    have hh := mul_le_mul_of_nonneg_left hL hη.le
    linarith [add_one_le_exp (L*(η/4)),Nat.cast_nonneg (α:=ℝ) t]

theorem seeds (hη : 0 < η) (ha : Pool.Abundant A R t₀ η) :
    ∀ᶠ E : ℝ in atTop, ∀ (P : Scale) (b K H t : ℕ),
    World K H P → Rates b K R t₀ t H E P.U →
    ∃ y ∈ Icc 1 R, ∃ v, Pool.Seed A P R t₀ t y v := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 ha
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop (4000/η)] with E he he'
  intro P b K H t w r
  have h : 4000 ≤ η*t := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (he'.trans r.Et)
  obtain ⟨M,hm,hE,hZ,ht,hs⟩ := pool_window w r hη h
  obtain ⟨a,ha,G,hG,hg,hsep⟩ := hY M (he.trans hE) P.banned (w.banned.trans hZ)
  exact ⟨a,ha,Pool.make_seed hm hη hZ hs ha (Nat.cast_le.mp (ht.trans hG)) hg hsep⟩
end
end E257.Finish
end

/- Cap257 -/
section
namespace E257.Finish
open Real Filter Grid Box
noncomputable section
variable {b K H R t₀ t D s : ℕ} {E U β : ℝ}

theorem cap (r : Rates b K R t₀ t H E U) (hd : (D:ℝ) ≤ E) (s : ℕ) :
    (D:ℝ)*(R*(U+1)^s+√(t:ℝ)) ≤ (U+1)^(s+3) := by
  have h : 2 ≤ U := by linarith [r.high]
  have hu : 1 ≤ U+1 := by linarith
  have h1 : (D:ℝ) ≤ U+1 := by linarith [r.Et,r.tU]
  have h2 : (R:ℝ) ≤ U+1 := by linarith [r.Et,r.tU,r.r]
  have h3 : √(t:ℝ) ≤ U+1 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith [r.tU]⟩
  have h4 := le_mul_of_one_le_right (by linarith : 0 ≤ U+1) (one_le_pow₀ (n:=s) hu)
  have h5 : R*(U+1)^s+√(t:ℝ) ≤ (U+1)*((U+1)*(U+1)^s) := by
    apply le_trans (b:=2*((U+1)*(U+1)^s))
    · linarith [mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith : 0 ≤ U+1) s)]
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact (mul_le_mul h1 h5 (by positivity) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

theorem cap_scale (hp : 0 < β) (hb : β < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ)+1 ≤ log K →
      (exp ((K:ℝ)^β)+1)^(s+3) ≤ exp ((K:ℝ)/8) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hb)).def (by norm_num : (0:ℝ)<1/32)),
    logNat.eventually (eventually_ge_atTop 3),eventually_ge_atTop (1:ℕ)] with K hk hl hk'
  intro s hs
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk'
  have hK0 := zero_lt_one.trans_le hK
  rw [Real.norm_of_nonneg (log_nonneg hK),Real.norm_of_nonneg (rpow_nonneg hK0.le _)] at hk
  have h1 : 1 ≤ (K:ℝ)^β := one_le_rpow hK hp.le
  have h2 : log (exp ((K:ℝ)^β)+1) ≤ 2*(K:ℝ)^β := by
    rw [log_le_iff_le_exp (by positivity),two_mul,exp_add]
    nlinarith [add_one_le_exp ((K:ℝ)^β)]
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  push_cast
  have h3 : (s:ℝ)+3 ≤ 2*log K := by linarith
  apply le_trans (mul_le_mul h3 h2 (log_nonneg (by linarith [exp_pos ((K:ℝ)^β)])) (by linarith))
  have h4 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (K:ℝ)^β)
  rw [mul_assoc,← rpow_add hK0,sub_add_cancel,rpow_one] at h4
  linarith
end
end E257.Finish
end

/- Construction257 -/
section
namespace E257.Finish
open Finset Real Filter Grid Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {b K H R t₀ t D : ℕ} {E X γ β a d e η : ℝ} {B : Finset ℕ}

theorem world_at (r : Rates b K R t₀ t H E (exp ((K:ℝ)^β)))
    (hs : ((scale γ β K X B).s:ℝ)+1 ≤ log K)
    (hX : exp (exp K) ≤ X) (hB : (B.card:ℝ) ≤ (scale γ β K X B).Z) :
    World K H (scale γ β K X B) := by
  refine ⟨hX,hB,?_,r.high,r.third,r.fourth,?_,?_,r.ready.big⟩
  · have h : 0 < X := (exp_pos _).trans_le hX
    simp only [scale,Real.rpow_def_of_pos h,← mul_div_assoc,mul_one]
  · have := r.ruler.2.1
    have := r.tH
    omega
  · exact Nat.cast_le.mp (by linarith [Real.log_le_self (Nat.cast_nonneg K)] :
      ((scale γ β K X B).s:ℝ) ≤ K)

theorem floor_pos (hg : 0 < γ) :
    ∀ᶠ K : ℕ in atTop, 0 < ⌊γ*√(log K)⌋₊ := by
  filter_upwards [logNat.eventually (eventually_ge_atTop ((1/γ)^2))] with K hk
  have h := Real.le_sqrt_of_sq_le hk
  have h1 := (div_le_iff₀ hg).mp h
  exact Nat.floor_pos.mpr (by linarith)

theorem sample_scales (hi : A.Infinite) (hb : 2 ≤ b) (hr : ¬Irrational (S A b))
    (D : ℕ) (hg : 0 < γ) (ha : log 2 / 2 * γ^2 < a) (hd : a < d) (he : d < e)
    (hβ : e < β) (hβ' : β < 1) :
    OnScales γ β (fun K P => ¬Witness A P → Nonempty (Trials A b D P K)) := by
  obtain ⟨R,t₀,η,_,_,hη,hA⟩ := Pool.abundant hb hi hr
  have ha0 : 0 < a := lt_trans (by have := log_pos (by norm_num : (1:ℝ)<2); positivity) ha
  have ht : Tendsto (fun K : ℕ => exp ((K:ℝ)^a)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha0).comp tendsto_natCast_atTop_atTop)
  have hβ0 := ((ha0.trans hd).trans he).trans hβ
  unfold OnScales
  filter_upwards [rates ha0 hd he hβ hβ' b R t₀, ht.eventually (seeds hη hA),
    ht.eventually (eventually_ge_atTop (D:ℝ)),floor_pos hg,Box.stages_le hg,cap_scale hβ0 hβ',
    Box.tables hg ha (hd.trans he) (hβ.trans hβ')] with K r hv hD hs hlen hcap ht
  intro X hx B _ hB hn
  let P := scale γ β K X B
  have h1 : (P.s:ℝ) ≤ γ*√(log K) := Nat.floor_le (by positivity)
  have h2 := (hlen _ h1).2
  have w : World K (up e K) P := world_at r h2 hx hB
  have hR : R ≤ up e K := by have := r.ruler.2.2.1; have := r.tH; omega
  have h3 := ht P.s h1 (up e K) (Nat.le_ceil _) R hR
  exact close_grid w r (a:=a) rfl hb hs
    ((cap r hD P.s).trans (hcap P.s h2)) h3 (hv P b K (up e K) (up d K) w r) hn

theorem rational_at_zero (hD : 0 < D)
    (hu : ∃ u : ℕ → ℤ, ∀ m, (u m : ℝ) = D * T A b m) :
    ¬ Irrational (S A b) := by
  obtain ⟨u,hu⟩ := hu
  intro hi
  rw [irrational_iff_ne_rational] at hi
  apply hi (u 0) (D:ℤ) (by omega)
  have h := hu 0
  rw [initial] at h
  rw [Int.cast_natCast]
  exact (eq_div_iff (by positivity : (D : ℝ) ≠ 0)).2 (by rw [h, mul_comm])

theorem construction (hi : A.Infinite) (hb : 2 ≤ b) : SmallRadix.Construction A b := by
  intro D hD hu γ β hg hβ hβ'
  obtain ⟨a,ha,h1⟩ := exists_between hβ
  obtain ⟨d,hd,h2⟩ := exists_between h1
  obtain ⟨e,he,h3⟩ := exists_between h2
  exact sample_scales hi hb (rational_at_zero hD hu) D hg ha hd he h3 hβ'

theorem remaining : SmallRadix.Remaining :=
  fun _ _ hi _ hb => construction hi hb
end
end E257.Finish
end

/- Certificate257 -/
section
/-! Main results of the small-radix manuscript. The statements below expand the
series, scale, forbidden-set condition and both prime-factor hypotheses. -/
namespace E257.Certificate
open Real Finset Filter
open scoped Classical
noncomputable section
variable {A : Set ℕ} {b : ℕ} {γ β c ξ : ℝ}

theorem endpoints (hi : A.Infinite) (h0 : 0 ∉ A) (hb : 2 ≤ b) :
    (¬ Irrational (S A b) → SmallRadix.Growing A) ∧
    (∀ c : ℝ, 0 < c → c < √(2 / log 2) → Low A c → Irrational (S A b)) ∧
    (∀ c ξ : ℝ, 0 < c → c < √(2 / log 2) → 0 < ξ →
      Mixed A c ξ → Irrational (S A b)) :=
  SmallRadix.conditional_conclusions Finish.remaining hi h0 hb

/-- Theorem 1, uniform in the real scale X and in the forbidden primes. -/
theorem growing_layers (hi : A.Infinite) (h0 : 0 ∉ A) (hb : 2 ≤ b)
    (hr : ¬ Irrational (∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0))
    (hg : 0 < γ) (hβ : log 2 / 2 * γ^2 < β) (hβ' : β < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ X : ℝ, exp (exp K) ≤ X →
      let s := ⌊γ * √(log K)⌋₊
      let U := exp ((K:ℝ)^β)
      let Z := X ^ (1 / U)
      ∀ B : Finset ℕ, (∀ p ∈ B, Nat.Prime p) → (B.card:ℝ) ≤ Z →
        ∃ d ∈ A, (d:ℝ) ≤ 3*X ∧ s < d.primeFactors.card ∧
          d.primeFactors.card ≤ d.primeFactorsList.length ∧
          (d.primeFactorsList.length:ℝ) ≤ U ∧
          ∃ c e : ℕ, d = c*e ∧ (c:ℝ) ≤ X^(1/U^2) ∧ 1 < e ∧ Squarefree e ∧
            ∀ p : ℕ, p.Prime → p ∣ e → Z < p ∧ p ∉ B :=
  (endpoints hi h0 hb).1 hr γ β hg hβ hβ'

/-- Corollary 2, part 1. -/
theorem low (hi : A.Infinite) (h0 : 0 ∉ A) (hb : 2 ≤ b)
    (hc : 0 < c) (hlt : c < √(2 / log 2))
    (h : ∀ᶠ d : ℕ in atTop, d ∈ A → (d.primeFactors.card:ℝ) ≤ c*√(log (log (log d)))) :
    Irrational (∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0) :=
  (endpoints hi h0 hb).2.1 c hc hlt h

/-- Corollary 2, part 2. -/
theorem mixed (hi : A.Infinite) (h0 : 0 ∉ A) (hb : 2 ≤ b)
    (hc : 0 < c) (hlt : c < √(2 / log 2)) (hx : 0 < ξ)
    (h : ∀ᶠ d : ℕ in atTop, d ∈ A →
      (d.primeFactors.card:ℝ) ≤ c*√(log (log (log (log d)))) ∨
      (log (log d))^ξ ≤ (d.primeFactorsList.length:ℝ)) :
    Irrational (∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0) :=
  (endpoints hi h0 hb).2.2 c ξ hc hlt hx h

theorem decimal_inside : (1.6986:ℝ) < √(2 / log 2) := by
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ h]
  linarith [log_two_lt_d9]

theorem low_16986 (hi : A.Infinite) (h0 : 0 ∉ A) (hb : 2 ≤ b)
    (h : ∀ᶠ d : ℕ in atTop, d ∈ A →
      (d.primeFactors.card:ℝ) ≤ 1.6986*√(log (log (log d)))) :
    Irrational (∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0) :=
  low hi h0 hb (by norm_num) decimal_inside h
end
end E257.Certificate
end


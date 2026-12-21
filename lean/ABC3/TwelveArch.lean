import ABC3.TwelveJacobi
namespace ABC3.Twelve.ArchBound
open Real NumberField
noncomputable section

def ratio (t : Triple) : ℝ := (t.a:ℝ)/t.c
theorem ca (t : Triple) : 0 < (t.c:ℝ) := by exact_mod_cast t.hc
theorem ratio_pos (t : Triple) : 0 < ratio t :=
  div_pos (by exact_mod_cast t.ha) (ca t)
theorem ratio_upper (t : Triple) : ratio t ≤ 1/2 := by
  rw [ratio,div_le_div_iff₀ (ca _) (by norm_num)]
  exact_mod_cast (by have := t.add;have := t.hab;omega : t.a * 2 ≤ 1*t.c)

theorem ratio_mul (t : Triple) : ratio t*t.c=t.a := div_mul_cancel₀ _ (ca t).ne'
theorem comp_mul (t : Triple) : (1-ratio t)*t.c=t.b := by
  rw [sub_mul,one_mul,ratio_mul,sub_eq_iff_eq_add'];exact_mod_cast t.add.symm

theorem cell_bounds {t : Triple} {s : ℕ} (h : cell t s) :
    (edge s:ℝ)/2^160 ≤ ratio t ∧ ratio t ≤ (edge (s+1):ℝ)/2^160 := by
  rw [ratio,div_le_div_iff₀ (by positivity) (ca t),div_le_div_iff₀ (ca t) (by positivity)]
  rw [mul_comm (t.a:ℝ)]
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

def scale (c : ℝ) (j i : ℕ) := c^((j:ℝ)/6) * (c^i)^2
def half (x y : ℂ) (j i : ℕ) := ‖x^j*hom j i (x^12) (y^12)‖^2
def both (x y : ℂ) (j i : ℕ) := half x y j i + half y x j i

theorem swap (x y : ℂ) (j i : ℕ) : both x y j i=both y x j i := add_comm _ _

theorem factor_one {c : ℝ} (hc : 0<c) (j : ℕ) {x t a : ℂ}
    (ht : ‖t‖=c) (hx : x^12=a*t) {M : ℝ} (hm : 0≤M) (h : ‖a‖^j ≤ M^6) :
    ‖x^j‖^2 ≤ M*c^((j:ℝ)/6) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (6:ℕ) ≠ 0)).mp
  rw [← pow_mul,norm_pow,pow_right_comm,show 2*6=12 by rfl,← norm_pow,hx,norm_mul,ht,
    mul_pow,mul_pow,← Real.rpow_mul_natCast hc.le]
  rw [show (j:ℝ)/6*↑(6:ℕ)=j by push_cast;ring,Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem half_le {c M : ℝ} (hc : 0<c) (j i : ℕ) {x y t a b : ℂ}
    (ht : ‖t‖=c) (hx : x^12=a*t) (hy : y^12=b*t)
    (hm : 0≤M) (h : ‖a‖^j≤M^6) :
    half x y j i ≤ scale c j i*(M*‖hom j i a b‖^2) := by
  rw [half,norm_mul,mul_pow,hx,hy,hom_scale,norm_mul,mul_pow,norm_pow t,ht]
  apply le_trans (mul_le_mul_of_nonneg_right (factor_one hc j ht hx hm h) (by positivity))
  unfold scale
  exact le_of_eq (by ring)

theorem both_le {c M N U W : ℝ} (hc : 0<c) {j i : ℕ} {x y t a b : ℂ}
    (ht : ‖t‖=c) (hx : x^12=a*t) (hy : y^12=b*t)
    (hm : 0≤M) (hn : 0≤N) (h : ‖a‖^j≤M^6) (k : ‖b‖^j≤N^6)
    (f : ‖hom j i a b‖^2≤U) (g : ‖hom j i b a‖^2≤W) :
    both x y j i ≤ scale c j i*(M*U+N*W) := by
  have l := add_le_add (half_le hc j i ht hx hy hm h) (half_le hc j i ht hy hx hn k)
  rw [← mul_add] at l
  exact l.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left f hm) (mul_le_mul_of_nonneg_left g hn))
    (by unfold scale;positivity))

variable {E : Type} [Field E] [NumberField E] {t : Triple} {τ : Test}
theorem norm_complex (e : Cover E t τ) (σ : Arch E) (j i : ℕ) :
    ‖σ (e.coords j i).1‖^2+‖σ (e.coords j i).2‖^2=both (σ e.X) (σ e.Y) j i := by
  change ‖(rowMap σ.toRingHom (e.coords j i)).1‖^2+‖(rowMap σ.toRingHom (e.coords j i)).2‖^2=_
  rw [e.coords_map];rfl

theorem norm_pos (e : Cover E t τ) (σ : Arch E) {j : ℕ} (hj : j∈names) (i : ℕ) :
    0 < both (σ e.X) (σ e.Y) j i := by
  rw [← norm_complex e]
  have h := e.mark_ne hj i
  by_cases a : (e.coords j i).1=0
  · have b : (e.coords j i).2 ≠ 0 := fun b => h (by simp [Cover.mark,twist,a,b])
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr b)))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr a))) (sq_nonneg _)

theorem mark_upper (e : Cover E t τ) {j : ℕ} (hj : j∈names) {i : ℕ} {A : ℝ}
    (b : ∀ e : Cover ℂ t τ, both e.X e.Y j i ≤ scale t.c j i * A) :
    e.height j i ≤ ((i:ℝ)+j/12)*log t.c + log A/2 := by
  have hc := ca t
  have w (σ : Arch E) : localArch σ (e.coords j i) ≤ ((i:ℝ)+j/12)*log t.c + log A/2 := by
    have h := b (e.map σ.toRingHom)
    change both (σ e.X) (σ e.Y) j i ≤ _ at h
    have hp := norm_pos e σ hj i
    have hs : 0< scale t.c j i := by unfold scale;positivity
    have u := pos_of_mul_pos_right (hp.trans_le h) hs.le
    rw [localArch,norm_complex e]
    have q := Real.log_le_log hp h
    rw [log_mul hs.ne' u.ne',scale,log_mul (by positivity) (by positivity),
      log_rpow hc,log_pow,log_pow] at q
    push_cast at q
    linarith only [q]
  rw [Cover.height,div_le_iff₀ (degree_pos E),← card_arch]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun σ _ => w σ)).trans
    (by simp [mul_comm,mul_add])

end
end ABC3.Twelve.ArchBound

namespace ABC3.Twelve.ArchBound
open Real
open scoped ComplexConjugate
noncomputable section
variable {t : Triple} {τ : Test} {j i : ℕ}
  {M N a b x y : ℝ}


def posFormula (q : List ℕ) (a b M N : ℝ) :=
  M*(Table.eval a b q)^2 + N*(Table.eval b a q)^2

theorem real_sq (h : Table.listed j i) (x y : ℝ) :
    ‖hom j i (x:ℂ) y‖^2=(Table.eval x y (Table.row j i))^2 := by
  have e : (↑(Table.eval x y (Table.row j i)):ℂ) =
      hom j i (x:ℂ) y :=
    (Table.eval_map Complex.ofRealHom x y _).trans (Table.row_hom h _ _)
  rw [← e,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem pos_estimate (h : Table.listed j i) {X Y : ℂ} (hx : 0≤x) (hy : 0≤y)
    (hX : X^12=(x:ℂ)*t.c) (hY : Y^12=(y:ℂ)*t.c)
    (ha : x≤a) (hb : y≤b) (hm : 0≤M) (hn : 0≤N)
    (am : a^j≤M^6) (bn : b^j≤N^6) :
    both X Y j i ≤ scale t.c j i * posFormula (Table.row j i) a b M N := by
  apply both_le (ca t) (Complex.norm_natCast _) hX hY hm hn
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    exact (pow_le_pow_left₀ hx ha j).trans am
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
    exact (pow_le_pow_left₀ hy hb j).trans bn
  · rw [real_sq h]
    exact pow_le_pow_left₀ (Table.eval_nonneg _ hx hy) (Table.eval_mono _ hx hy ha hb) _
  · rw [real_sq h]
    exact pow_le_pow_left₀ (Table.eval_nonneg _ hy hx) (Table.eval_mono _ hy hx hb ha) _

theorem pos_cyclic (e : Cover ℂ t τ) (hc : τ=Test.B ∨ τ=Test.S) (h : Table.listed j i)
    (ha : ratio t ≤ a) (hm : 0≤M) (am : a^j≤M^6) :
    both e.X e.Y j i ≤ scale t.c j i * posFormula (Table.row j i) a 1 M 1 := by
  have x : e.X^12=(t.a:ℂ) ∧ e.Y^12=(t.c:ℂ) := by
    rcases hc with rfl|rfl <;>
      simpa [Test.num,Test.den] using e.cyclicEq (by decide)
  have u : (ratio t:ℂ)*t.c=t.a := by
    norm_cast; exact ratio_mul t
  apply pos_estimate h (ratio_pos t).le (by norm_num : (0:ℝ)≤1) _ _ ha le_rfl hm
    (by norm_num) am (by simp)
  · rw [u,x.1]
  · simp [x.2]

theorem real_powers (e : Cover ℂ t .X) :
    let s := √(1-ratio t)
    let A := (↑((1+s)^2:ℝ):ℂ)*t.c
    let B := (↑((1-s)^2:ℝ):ℂ)*t.c
    (e.X^12=A ∧ e.Y^12=B) ∨ (e.X^12=B ∧ e.Y^12=A) := by
  intro s A B
  have hi : 0≤1-ratio t := by linarith [ratio_upper t]
  have w : (s:ℂ)^2*t.c=t.b := by
    norm_cast;rw [show s^2=1-ratio t from Real.sq_sqrt hi,comp_mul]
  have r : e.r^2=(t.c:ℂ) := e.r_sq (by rfl)
  have u : e.u^2=(t.b:ℂ) := by rw [e.u_sq (by rfl)]; simp [Test.num]
  have q : (e.r*e.u)^2=((s:ℂ)*t.c)^2 := by
    rw [mul_pow,r,u,mul_pow]
    linear_combination -(t.c:ℂ)*w
  have xx := e.plus.symm
  have yy := e.minus.symm
  rw [show 12=6*2 by rfl,pow_mul,pow_mul,xx,yy]
  unfold A B
  push_cast
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with h|h
  · left
    constructor
    · linear_combination r + u + 2*h - w
    · linear_combination r + u - 2*h - w
  · right
    constructor
    · linear_combination r + u + 2*h - w
    · linear_combination r + u - 2*h - w

theorem pos_both (e : Cover ℂ t .X) (h : Table.listed j i)
    (ha : (1+√(1-ratio t))^2 ≤ a) (hb : (1-√(1-ratio t))^2 ≤ b)
    (hm : 0≤M) (hn : 0≤N) (am : a^j≤M^6) (bn : b^j≤N^6) :
    both e.X e.Y j i ≤ scale t.c j i * posFormula (Table.row j i) a b M N := by
  rcases real_powers e with ⟨X,Y⟩|⟨Y,X⟩
  · exact pos_estimate h (sq_nonneg _) (sq_nonneg _) X Y ha hb hm hn am bn
  · rw [swap]
    exact pos_estimate h (sq_nonneg _) (sq_nonneg _) X Y ha hb hm hn am bn

end
end ABC3.Twelve.ArchBound

namespace ABC3.Twelve.ArchBound
open Real
open scoped ComplexConjugate
noncomputable section
variable {t : Triple} {τ : Test} {j i : ℕ}
  {M N a b x y : ℝ}


theorem circle_powers (e : Cover ℂ t .D) :
    ‖e.X^12‖=t.c ∧ ‖e.Y^12‖=t.c ∧
    e.X^12 + e.Y^12=↑(2*(1-2*ratio t):ℝ)*t.c := by
  have r : e.r^2=(t.b:ℂ) := e.r_sq rfl
  have u : e.u^2= -(t.a:ℂ) := by rw [e.u_sq rfl];simp [Test.num]
  have eq : conj (e.X^6)=e.Y^6 := by
    rw [← e.plus,← e.minus,map_add,conj_pos_sqrt t.hb r,conj_neg_sqrt t.ha u,sub_eq_add_neg]
  have q : e.X^6*e.Y^6=(t.c:ℂ) := e.product rfl
  have d := congrArg norm q
  rw [norm_mul,Complex.norm_natCast] at d
  have h : ‖e.Y^6‖=‖e.X^6‖ := by rw [← eq,Complex.norm_conj]
  have hc : ((1-2*ratio t:ℝ):ℂ)*t.c=t.b-(t.a:ℂ) := by
    have ha : 1*↑t.c-2*ratio t*t.c=t.b-(t.a:ℝ) := by
      rw [mul_assoc,ratio_mul,one_mul]
      linarith only [show (t.a:ℝ)+t.b=t.c by exact_mod_cast t.add]
    have w : (1-2*ratio t)*(t.c:ℝ)=t.b-(t.a:ℝ) := by rw [sub_mul];exact ha
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal w
  rw [show 12=6*2 by rfl,pow_mul,pow_mul]
  refine ⟨?_,?_,?_⟩
  · rw [norm_pow,pow_two,← h];simpa [h] using d
  · rw [norm_pow,pow_two,h];simpa [h] using d
  · rw [← e.plus,← e.minus,Complex.ofReal_mul,mul_assoc,hc,Complex.ofReal_ofNat]
    linear_combination 2*r+2*u

theorem circle_div (e : Cover ℂ t .D) :
    let z := e.X^12/e.Y^12
    ‖z‖=1 ∧ 1+z.re=2*(1-2*ratio t)^2 := by
  intro z
  obtain ⟨a,b,h⟩ := circle_powers e
  have nz := pow_ne_zero 12 e.nonzero.2
  have q : ‖z‖=1 := by rw [show z=e.X^12/e.Y^12 by rfl,norm_div,a,b,div_self (ca t).ne']
  refine ⟨q,?_⟩
  have g : ‖z+1‖^2=(2*(1-2*ratio t))^2 := by
    have f : ‖z+1‖ = ‖((2*(1-2*ratio t):ℝ):ℂ)‖ := by
      rw [show z=e.X^12/e.Y^12 by rfl,div_add_one nz,h,norm_div,norm_mul,Complex.norm_natCast,
        b,mul_div_cancel_right₀ _ (ca t).ne']
    rw [f,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im] at g
  have r : z.re*z.re+z.im*z.im=1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,q,one_pow]
  linarith only [g,r]

theorem circle_same {z : ℂ} (hz : ‖z‖=1) (j i : ℕ) :
    ‖hom j i 1 z‖=‖hom j i z 1‖ := by
  have e := hom_map (starRingEnd ℂ) j i z 1
  rw [map_one,conj_of_unit hz] at e
  have k := hom_scale j i z⁻¹ 1 z
  have ne := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  rw [inv_mul_cancel₀ ne,one_mul,←e] at k
  rw [k,norm_mul,Complex.norm_conj,norm_pow,hz,one_pow,mul_one]

theorem circle_bound (e : Cover ℂ t .D) (h : Table.listed j i)
    (pos : Horner.positive (Horner.square (Table.row j i))) (ha : a≤ratio t) :
    both e.X e.Y j i ≤ scale t.c j i *
      (2*Horner.value (2*(1-2*a)^2) (Horner.square (Table.row j i))) := by
  let z := e.X^12/e.Y^12
  obtain ⟨hz,hr⟩ := circle_div e
  have v : 2*(1-2*ratio t)^2 ≤ 2*(1-2*a)^2 := by
    have u : 0≤1-2*ratio t := by linarith [ratio_upper t]
    gcongr
  have b : ‖hom j i z 1‖^2 ≤ Horner.value (2*(1-2*a)^2) (Horner.square (Table.row j i)) := by
    rw [← Table.row_hom h,Horner.norm_eq hz,hr]
    exact (Horner.increasing pos (by positivity) v).2
  have hx : e.X^12=z*e.Y^12 := (div_mul_cancel₀ _ (pow_ne_zero _ e.nonzero.2)).symm
  have k := both_le (ca t) (circle_powers e).2.1 hx
    (show e.Y^12=1*e.Y^12 by simp) (show (0:ℝ)≤1 by norm_num) (show (0:ℝ)≤1 by norm_num)
    (by rw [hz,one_pow,one_pow]) (by simp) b ((congrArg (·^2) (circle_same hz j i)).le.trans b)
  simpa only [one_mul,← two_mul] using k

end
end ABC3.Twelve.ArchBound

namespace ABC3.Twelve.ArchBound
open Real
open scoped ComplexConjugate
noncomputable section
variable {t : Triple} {τ : Test} {j i : ℕ}
  {M N a b x y : ℝ}


variable {l h d : ℕ} {q : Horner.Expansion}
theorem negative (e : Cover ℂ t .C) (listed : Table.listed j i)
    (p : Horner.Valid j i q) (hd : 0<d) (hb : h≤d)
    (u : (l:ℝ)/d ≤ ratio t) (w : ratio t ≤ (h:ℝ)/d)
    (hm : 0≤M) (hn : 0≤N) (am : ((h:ℝ)/d)^j≤M^6) (bn : (1-(l:ℝ)/d)^j≤N^6) :
    both e.X e.Y j i ≤ scale t.c j i *
      (M*((Horner.top i l h d q.plus:ℝ)/Horner.bottom i d) +
       N*((Horner.top i l h d q.minus:ℝ)/Horner.bottom i d)) := by
  obtain ⟨X,Y⟩ := e.cyclicEq (by decide)
  simp only [Test.num,Test.den,Int.cast_neg,Int.cast_natCast] at X Y
  have hu : e.X^12=↑(-ratio t:ℝ)*(t.c:ℂ) := by
    rw [X,Complex.ofReal_neg,neg_mul,← Complex.ofReal_natCast t.c,← Complex.ofReal_mul,ratio_mul]
    simp
  have hv : e.Y^12=↑(1-ratio t:ℝ)*(t.c:ℂ) := by
    rw [Y,← Complex.ofReal_natCast t.c,← Complex.ofReal_mul,comp_mul];simp
  apply both_le (ca t) (Complex.norm_natCast _) hu hv hm hn
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos (ratio_pos t)]
    exact (pow_le_pow_left₀ (ratio_pos t).le w j).trans am
  · have r : 0≤1-ratio t := by linarith [ratio_upper t]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r]
    exact (pow_le_pow_left₀ r (sub_le_sub_left u 1) j).trans bn
  · rw [real_sq listed]
    exact Horner.bound_at (Table.row_length listed) p.plus p.eqn₁ hd hb u w
  · rw [real_sq listed,← Table.reverse]
    exact Horner.bound_at (by rw [List.length_reverse,Table.row_length listed])
      p.minus p.eqn₂ hd hb u w

def circleTop (l d : ℕ) (q : Horner.Expansion) :=
  2*(Horner.packed (2*(d-2*l)^2) (d^2) q.sq).toNat
def circleBottom (i d : ℕ) := (d^2)^(i+1)

theorem circle (e : Cover ℂ t .D) (listed : Table.listed j i)
    (p : Horner.Valid j i q) (hd : 0<d)
    (u : (l:ℝ)/d ≤ ratio t) :
    both e.X e.Y j i ≤ scale t.c j i *
      ((circleTop l d q:ℝ)/circleBottom i d) := by
  have le := u.trans (ratio_upper t)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at le
  have l2 : 2*l≤d := by
    rw [mul_comm,one_mul] at le
    exact_mod_cast le
  have v : Horner.positive (Horner.square (Table.row j i)) := p.sq ▸ p.pos
  refine le_trans (circle_bound e listed v u) (mul_le_mul_of_nonneg_left ?_
    (show 0≤scale t.c j i by have := ca t;unfold scale;positivity))
  have len : q.sq.length=i+1 := by rw [p.sq,Horner.square,(Horner.circle_len _).2.1,Table.row_length listed]
  have b : (↑(2*(d-2*l)^2:ℕ):ℝ)/(↑(d^2:ℕ))=2*(1-2*((l:ℝ)/d))^2 := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub l2]
    push_cast
    field_simp
  rw [circleTop,circleBottom,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    le_div_iff₀ (by positivity),mul_assoc,← p.sq,← b,← len,← Horner.packed_eq _ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast Int.self_le_toNat _

end
end ABC3.Twelve.ArchBound

namespace ABC3.Twelve.ArchBound
open Real

def R : ℕ := 10^12

/-- A common denominator for each cell and directed square-root
endpoints for the positive dihedral test. -/
structure Cell where
  L : ℕ
  H : ℕ
  D : ℕ
  up : ℕ
  down : ℕ
  deriving DecidableEq,Repr

def Cell.good (g : Cell) (i : ℕ) := decide (
  0<g.D ∧ g.L≤g.H ∧ g.H≤g.D ∧
  g.L*2^160 = edge i*g.D ∧ g.H*2^160=edge (i+1)*g.D ∧
  (g.D-g.L)*R^2 ≤ g.D*g.up^2 ∧ g.D*g.down^2 ≤ (g.D-g.H)*R^2 ∧ g.down ≤ R)

variable {g : Cell} {k j i : ℕ} {t : Triple}

theorem Rpos : (0:ℝ) < R := by norm_num [R]
theorem Cell.ok (h : g.good k) : 0<g.D ∧ g.L≤g.H ∧ g.H≤g.D := by
  obtain ⟨a,b,c,_⟩ := of_decide_eq_true h
  exact ⟨a,b,c⟩

theorem Cell.bounds (h : g.good k) (c : cell t k) :
    (g.L:ℝ)/g.D ≤ ratio t ∧ ratio t ≤ (g.H:ℝ)/g.D := by
  obtain ⟨a,_,_,b,d,_⟩ := of_decide_eq_true h
  have f : (g.L:ℝ)/g.D=(edge k:ℝ)/2^160 := by
    rw [div_eq_div_iff (by positivity) (by positivity)];exact_mod_cast b
  have m : (g.H:ℝ)/g.D=(edge (k+1):ℝ)/2^160 := by
    rw [div_eq_div_iff (by positivity) (by positivity)];exact_mod_cast d
  rw [f,m];exact cell_bounds c

theorem Cell.roots (h : g.good k) (c : cell t k) :
    (1+√(1-ratio t))^2 ≤ (↑((R+g.up)^2:ℕ):ℝ)/↑(R^2:ℕ) ∧
    (1-√(1-ratio t))^2 ≤ (↑((R-g.down)^2:ℕ):ℝ)/↑(R^2:ℕ) := by
  obtain ⟨d,l,m,_,_,a,b,u⟩ := of_decide_eq_true h
  obtain ⟨x,y⟩ := Cell.bounds h c
  have t0 := ratio_pos t
  have t1 : 0 ≤ 1-ratio t := by linarith [ratio_upper t]
  have t2 : 0 ≤ 1-√(1-ratio t) := by
    rw [sub_nonneg,← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num),Real.sq_sqrt t1]
    linarith
  have dp : 0 < (g.D:ℝ) := by exact_mod_cast d
  have rp := Rpos
  have w : √(1-ratio t) ≤ g.up/(R:ℝ) := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),Real.sq_sqrt t1,div_pow]
    apply (sub_le_sub_left x 1).trans
    rw [one_sub_div dp.ne',div_le_div_iff₀ dp (by positivity)]
    have e : (↑(g.D-g.L:ℕ):ℝ) * (R:ℝ)^2 ≤ (g.D:ℝ)*g.up^2 := by exact_mod_cast a
    rwa [Nat.cast_sub (l.trans m),mul_comm (g.D:ℝ)] at e
  have w' : (g.down:ℝ)/R ≤ √(1-ratio t) := by
    rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _),Real.sq_sqrt t1,div_pow]
    apply le_trans _ (sub_le_sub_left y 1)
    rw [one_sub_div dp.ne',div_le_div_iff₀ (by positivity) dp,mul_comm _ (g.D:ℝ)]
    have e : (g.D:ℝ)*(g.down:ℝ)^2 ≤ (↑(g.D-g.H:ℕ):ℝ)*R^2 := by exact_mod_cast b
    rwa [Nat.cast_sub m] at e
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub u,← div_pow,← div_pow,
    add_div,sub_div,div_self rp.ne']
  exact ⟨pow_le_pow_left₀ (by positivity) (add_le_add le_rfl w) _,
    pow_le_pow_left₀ t2 (sub_le_sub_left w' _) _⟩

def Cell.x (g : Cell) : Test → ℕ
  | .X => (R+g.up)^2
  | _ => g.H
def Cell.y (g : Cell) : Test → ℕ
  | .X => (R-g.down)^2
  | .C => g.D-g.L
  | _ => g.D
def Cell.den (g : Cell) : Test → ℕ
  | .X => R^2
  | _ => g.D

theorem Cell.den_pos (h : g.good k) (τ : Test) : 0 < g.den τ := by
  have := (Cell.ok h).1
  cases τ <;> unfold den <;> first | exact this | norm_num [R]

structure Powers where
  a : ℕ
  b : ℕ
  deriving DecidableEq,Repr

def Powers.fits (w : Powers) (g : Cell) (τ : Test) (j : ℕ) :=
  decide (g.x τ ^ j * R^6 ≤ w.a^6*(g.den τ)^j ∧ g.y τ ^ j * R^6 ≤ w.b^6*(g.den τ)^j)

theorem Powers.roots {w : Powers} {τ : Test} (a : g.good k) (h : w.fits g τ j) :
    ((g.x τ:ℝ)/g.den τ)^j ≤ ((w.a:ℝ)/R)^6 ∧
    ((g.y τ:ℝ)/g.den τ)^j ≤ ((w.b:ℝ)/R)^6 := by
  have dp := Cell.den_pos a τ
  have rp := Rpos
  obtain ⟨u,v⟩ := of_decide_eq_true h
  rw [div_pow,div_pow,div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by exact_mod_cast u,by exact_mod_cast v⟩

end ABC3.Twelve.ArchBound

namespace ABC3.Twelve.ArchBound
open Real

def posTop (w : Powers) (q : List ℕ) (x y : ℕ) :=
  w.a*(Table.eval x y q)^2+w.b*(Table.eval y x q)^2
def posBottom (i d : ℕ) := R*(d^i)^2

def negTop (w : Powers) (q : Horner.Expansion) (g : Cell) (i : ℕ) :=
  w.a*Horner.top i g.L g.H g.D q.plus + w.b*Horner.top i g.L g.H g.D q.minus
def negBottom (g : Cell) (i : ℕ) := R*Horner.bottom i g.D

def num (τ : Test) (g : Cell) (w : Powers) (q : Horner.Expansion) (j i : ℕ) :=
  match τ with
  | .D => circleTop g.L g.D q
  | .C => negTop w q g i
  | τ => posTop w (Table.row j i) (g.x τ) (g.y τ)

def denom (τ : Test) (g : Cell) (i : ℕ) :=
  match τ with
  | .D => circleBottom i g.D
  | .C => negBottom g i
  | τ => posBottom i (g.den τ)

variable {g : Cell} {k j i : ℕ} {t : Triple} {τ : Test}
  {w : Powers} {q : Horner.Expansion}

theorem den_pos (hg : g.good k) (τ : Test) (i : ℕ) : 0<denom τ g i := by
  have a := (Cell.ok hg).1
  have r : 0<R := by norm_num [R]
  cases τ <;> simp only [denom,posBottom,Cell.den,negBottom,circleBottom] <;>
    first | exact Nat.mul_pos r (Horner.bottom_pos _ a) | positivity

theorem scaled_eval (r : List ℕ) (hr : r.length=i+1) {x y d : ℕ} (hd : 0<d) :
    (↑(Table.eval x y r:ℕ):ℝ) = Table.eval ((x:ℝ)/d) (y/d) r * (d:ℝ)^i := by
  have u : (d:ℝ)≠0 := by positivity
  have e := Table.scale ((x:ℝ)/d) (y/d) d r
  rw [div_mul_cancel₀ _ u,div_mul_cancel₀ _ u,hr,Nat.add_sub_cancel] at e
  rw [Table.eval_cast];exact e

theorem scaled_pos {x y d : ℕ} (w : Powers) (h : Table.listed j i) (hd : 0<d) :
    (posTop w (Table.row j i) x y:ℝ)/posBottom i d =
      posFormula (Table.row j i) (x/d) (y/d) (w.a/R) (w.b/R) := by
  have := Rpos
  rw [posTop,posBottom,posFormula]
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,scaled_eval _ (Table.row_length h) hd]
  field_simp

theorem scaled_neg (w : Powers) (q : Horner.Expansion) (g : Cell) (i : ℕ) :
    (negTop w q g i:ℝ)/negBottom g i =
      ((w.a:ℝ)/R)*((Horner.top i g.L g.H g.D q.plus:ℝ)/Horner.bottom i g.D) +
      ((w.b:ℝ)/R)*((Horner.top i g.L g.H g.D q.minus:ℝ)/Horner.bottom i g.D) := by
  rw [negTop,negBottom,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,add_div,
     div_mul_div_comm,div_mul_div_comm]

theorem arc (e : Cover ℂ t τ) (h : Table.listed j i)
    (hg : g.good k) (c : cell t k) (roots : w.fits g τ j) (check : Horner.Valid j i q) :
    both e.X e.Y j i ≤ scale t.c j i * ((num τ g w q j i:ℝ)/denom τ g i) := by
  obtain ⟨a,b⟩ := Cell.bounds hg c
  obtain ⟨d,l,u⟩ := Cell.ok hg
  obtain ⟨f,m⟩ := Powers.roots hg roots
  have rp := Rpos
  cases τ
  all_goals simp only [Cell.x,Cell.y,Cell.den] at f m
  case B =>
    simp only [num,denom]
    rw [scaled_pos w h (Cell.den_pos hg _)]
    have v := pos_cyclic e (.inl rfl) h b (by positivity : (0:ℝ)≤w.a/R) f
    have one : (1:ℝ) ≤ w.b/R := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 6≠(0:ℕ))).mp
      simpa [div_self (by positivity : (g.D:ℝ)≠0)] using m
    simp only [Cell.x,Cell.y,Cell.den,div_self (by positivity : (g.D:ℝ)≠0)]
    apply v.trans
    unfold posFormula
    have := ca t
    unfold scale
    gcongr
  case S =>
    simp only [num,denom]
    rw [scaled_pos w h (Cell.den_pos hg _)]
    have v := pos_cyclic e (.inr rfl) h b (by positivity : (0:ℝ)≤w.a/R) f
    have one : (1:ℝ) ≤ w.b/R := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 6≠(0:ℕ))).mp
      simpa [div_self (by positivity : (g.D:ℝ)≠0)] using m
    simp only [Cell.x,Cell.y,Cell.den,div_self (by positivity : (g.D:ℝ)≠0)]
    apply v.trans
    unfold posFormula
    have := ca t
    unfold scale
    gcongr
  case C =>
    rw [num,denom,scaled_neg]
    rw [Nat.cast_sub (l.trans u),sub_div,div_self (by positivity : (g.D:ℝ)≠0)] at m
    exact negative e h check d u a b (by positivity) (by positivity) f m
  case X =>
    simp only [num,denom]
    rw [scaled_pos w h (Cell.den_pos hg _)]
    exact pos_both e h (Cell.roots hg c).1 (Cell.roots hg c).2 (by positivity) (by positivity) f m
  case D => exact circle e h check d a

end ABC3.Twelve.ArchBound


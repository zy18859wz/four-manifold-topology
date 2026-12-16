module

public import Brunnian.Bing.Assembly

/-!
# The two projected crossings of the first annulus

The projection retains the point of the zero section and the real
coordinate in its normal disk. At both projected intersections the
first annulus has height zero. The second pair has heights of strictly
opposite signs. We retain the whole crossing circles and their
neighborhoods when choosing the rounding supports.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits

/-- Both branches of a projected crossing, expressed in product
coordinates. The sign is the sign of the sheet of the second pair. -/
structure Clasp (L : Fin 2 → Region) (x y : V) (s : ℝ) : Prop where
  tube : x ∈ L 0
  sheet : y ∈ L 1
  base : shadow x = shadow y
  abscissa : x 0 = y 0
  overUnder : 0 < s * (y 1 - x 1)

namespace Parameters

variable (P : Parameters) (D : Disks) {s : ℝ}

def tubePoint (s : ℝ) : V → V := ray 0 (P.a*(s*cos P.α)) ∘ D.δ 0
def sheetPoint (s : ℝ) : V → V := ray P.α (s*P.a) ∘ D.δ 0

def crossing (s : ℝ) : Region :=
  (Round.k ∘ P.tubePoint D s) '' sphere 1 ∪ (Round.k ∘ P.sheetPoint D s) '' sphere 1

def guard : Region := P.crossing D 1 ∪ P.crossing D (-1)

theorem param_bound (hs : s^2 = 1) : s*cos P.α ∈ Ioo (-1:ℝ) 1 := by
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;>
    constructor <;> linarith [P.cos_pos,P.cos_lt]

theorem param_closed (hs : s^2 = 1) : s*cos P.α ∈ Icc (-1:ℝ) 1 :=
  Ioo_subset_Icc_self (P.param_bound hs)

theorem clasp (hs : s^2 = 1) {p : V} (hp : p ∈ sphere 1) :
    Clasp (P.pattern D) (P.tubePoint D s p) (P.sheetPoint D s p) s := by
  have hd := (D.chart 0).maps (sphere_disk_subset 1 hp)
  refine ⟨Or.inr ⟨_,P.param_closed hs,p,hp,rfl⟩,
    Or.inl ?_,rfl,?_,?_⟩
  · have off : D.δ 0 p ∉ D.δ 1 '' openDisk := by
      rintro ⟨q,hq,he⟩
      exact disjoint_left.mp (D.apart (show (0:Fin 2) ≠ 1 by decide))
        ⟨p,sphere_disk_subset 1 hp,rfl⟩ ⟨q,hq.1,he⟩
    have he : P.sheetPoint D s p ∈ P.punctured D 1 s := ⟨D.δ 0 p,⟨hd,off⟩,rfl⟩
    rcases sq_eq_one_iff.mp hs with rfl|rfl
    · exact Or.inl he
    · exact Or.inr he
  · change P.a*(s*cos P.α)*cos 0 = s*P.a*cos P.α
    rw [cos_zero];ring
  · change 0 < s*(s*P.a*sin P.α-P.a*(s*cos P.α)*sin 0)
    rw [sin_zero,mul_zero,sub_zero,mul_assoc s P.a,sign_cancel hs]
    exact mul_pos P.a_pos P.sin_pos

theorem tubePoint_coords (s : ℝ) (p : V) :
    P.tubePoint D s p 0 = s*P.a*cos P.α ∧ P.tubePoint D s p 1 = 0 := by
  change P.a*(s*cos P.α)*cos 0 = _ ∧ P.a*(s*cos P.α)*sin 0 = _
  rw [cos_zero,sin_zero,mul_zero]; constructor <;> ring

theorem sheetPoint_coords (s : ℝ) (p : V) :
    P.sheetPoint D s p 0 = s*P.a*cos P.α ∧ P.sheetPoint D s p 1 = s*P.a*sin P.α := ⟨rfl,rfl⟩

theorem compact_crossing (hs : s^2 = 1) : IsCompact (P.crossing D s) := by
  have hc (θ : ℝ) {t : ℝ} (ht : t^2 ≤ 1) :
      IsCompact ((sheet θ t ∘ D.δ 0) '' sphere 1) :=
    compact_circle.image_of_continuousOn
      (((sheet_emb ht θ).comp (D.chart 0)).smooth.mono (sphere_disk_subset 1)).continuousOn
  exact (hc 0 (P.small (P.param_closed hs)).le).union
    (hc P.α (t := s*P.a) (by rw [mul_pow,hs,one_mul];exact P.a_sq.le))

theorem compact_guard : IsCompact (P.guard D) :=
  (P.compact_crossing D (by norm_num)).union (P.compact_crossing D (by norm_num))

theorem corner_length (i : Fin 2) {x : V} (hx : x ∈ P.joints D i) :
    |along (P.θ i) x| = P.r := by
  have h {t : ℝ} (ht : t^2 = 1) {p : V} (hp : p ∈ sphere 1) :
      |along (P.θ i) ((P.central D i ∘ panel t) p)| = P.r := by
    rw [comp_apply,central,P.bridge_at _ _ _ (sphere_disk_subset 1 hp),abs_mul,
      norm_sign ht,abs_of_pos P.r_pos,mul_one]
  rcases hx with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩ <;> exact h (by norm_num) hp

theorem tubePoint_off (hs : s^2 = 1) (p : V) :
    Round.k (P.tubePoint D s p) ∉ P.joints D 0 := by
  intro h
  have e := P.corner_length D 0 h
  have he : along 0 (Round.k (P.tubePoint D s p)) = P.r * (s*cos P.α) := by
    rw [along_k,tubePoint,comp_apply,along_ray,r];ring
  rw [θ₀,he,abs_mul,abs_of_pos P.r_pos,abs_mul,norm_sign hs,one_mul,
    abs_of_pos P.cos_pos] at e
  exact (mul_lt_of_lt_one_right P.r_pos P.cos_lt).ne e

theorem corner_shadow (i : Fin 2) {y : V} (hy : y ∈ cap)
    (h : Round.k y ∈ P.joints D i) : shadow y ∈ D.δ i '' disk 2 := by
  have step {t : ℝ} (ht : t^2 = 1) {p : V} (hp : p ∈ sphere 1)
      (e : (P.central D i ∘ panel t) p = Round.k y) :
      shadow y ∈ D.δ i '' disk 2 := by
    have hm := panel_maps ht (sphere_disk_subset 1 hp)
    have he := Round.k_emb.inj (P.strip_caps (P.θ i) (D.chart i) hm) hy e
    rw [← he,P.strip_high _ (D.chart i) hm]
    exact ⟨_,foot_maps hm,rfl⟩
  rcases h with ⟨p,hp,e⟩|⟨p,hp,e⟩ <;> exact step (by norm_num) hp e

theorem sheetPoint_off (hs : s^2 = 1) {p : V} (hp : p ∈ sphere 1) :
    Round.k (P.sheetPoint D s p) ∉ P.joints D 1 := by
  intro h
  have hd := (D.chart 0).maps (sphere_disk_subset 1 hp)
  have hy : P.sheetPoint D s p ∈ cap :=
    ray_cap hd (by rw [mul_pow,hs,one_mul];exact P.a_sq.le) _
  have he := P.corner_shadow D 1 hy h
  rw [sheetPoint,comp_apply,shadow_ray hd] at he
  exact disjoint_left.mp (D.apart (by decide : (0:Fin 2) ≠ 1))
    ⟨p,sphere_disk_subset 1 hp,rfl⟩ he

theorem other_off {i j : Fin 2} (hij : i ≠ j) {x : V} (hx : x ∈ P.pattern D i) :
    Round.k x ∉ P.joints D j := by
  have hr := (P.pattern_image D i).le ⟨x,hx,rfl⟩
  exact fun h => disjoint_left.mp (P.raw_apart D hij) (P.rim_in D i hr)
    (P.rim_in D j (P.joints_in D j h))

theorem off_crossing (i : Fin 2) (hs : s^2 = 1) :
    Disjoint (P.joints D i) (P.crossing D s) := by
  apply disjoint_right.mpr
  rintro _ (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  · by_cases h : i = 0
    · subst i;exact P.tubePoint_off D hs p
    exact P.other_off D (Ne.symm h) (P.clasp D hs hp).tube
  · by_cases h : i = 1
    · subst i;exact P.sheetPoint_off D hs hp
    exact P.other_off D (Ne.symm h) (P.clasp D hs hp).sheet

theorem off_guard (i : Fin 2) : Disjoint (P.joints D i) (P.guard D) :=
  disjoint_union_right.mpr ⟨P.off_crossing D i (by norm_num),
    P.off_crossing D i (by norm_num)⟩

end Parameters
end Brunnian.Bing

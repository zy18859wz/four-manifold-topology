module

public import Brunnian.Bing.Main

/-!
# The complete projected clasp between components

Separate the absolute real coordinates of the outer two sheets from the
entire second component. Require the second rounding to stay away from the
first attaching disk in the base. Both conditions hold on open neighborhoods
of the respective corners. They suffice to classify every coincidence of the
two components under projection to the sphere and real normal coordinate.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Function Set Real KnotUnits KnotUnits.Stereo

/-- Projection retaining the real normal coordinate and the sphere point. -/
def realProjection (x : V) : V := pt (x 0) (x 2) (x 3) (x 4) 0

theorem realProjection_eq {x y : V} :
    realProjection x = realProjection y ↔ shadow x = shadow y ∧ x 0 = y 0 := by
  constructor
  · intro h
    have h₀ := congrArg (fun z : V => z 0) h
    exact ⟨congrArg (fun z : V => pt 0 0 (z 1) (z 2) (z 3)) h,h₀⟩
  · rintro ⟨h,k⟩
    change pt (x 0) (shadow x 2) (shadow x 3) (shadow x 4) 0 =
      pt (y 0) (shadow y 2) (shadow y 3) (shadow y 4) 0
    rw [h,k]

/-- Neither component has a self-crossing or singularity under projection.
The inverse recovers the suppressed coordinate by the slope of its diameter. -/
theorem Rounding.projection_emb {P : Parameters} {D : Disks} (R : Rounding P D)
    (face : bd4 cap = seam) (i : Fin 2) : IsEmb realProjection (R.pattern i) (plane 4) := by
  let f := fun y : V => pt (y 0) (sin (P.θ i) * y 0 / cos (P.θ i)) (y 1) (y 2) (y 3)
  refine ⟨fun _ _ => pt_plane4 _ _ _ _,.of_contDiff ?_,f,?_,.of_contDiff ?_⟩
  · unfold realProjection
    apply smooth_code <;> fun_prop
  · intro x hx
    have hm : Round.k x ∈ R.surface i := (R.pattern_image face i).le ⟨x,hx,rfl⟩
    have hz := (R.body_sub i (R.surface_sub i hm)).2
    rw [across_k] at hz
    have h : across (P.θ i) x = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have c : 0 < cos (P.θ i) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · simp
      · exact P.cos_pos
    have he : sin (P.θ i) * x 0 / cos (P.θ i) = x 1 := by
      rw [div_eq_iff c.ne',mul_comm (x 1)]
      exact (sub_eq_zero.mp h).symm
    change pt (x 0) (sin (P.θ i) * x 0 / cos (P.θ i)) (x 2) (x 3) (x 4) = x
    rw [he]
    exact unpack (inside_subset (R.pattern_inside face i hx)).1
  · unfold f
    apply smooth_code <;> fun_prop

/-- The two prescribed circles of transverse inter-component crossings
exhaust the projected coincidences. Each pair determines its sign and
its point of the attaching circle uniquely. -/
def ExactClasp (P : Parameters) (D : Disks) (L : Fin 2 → Region) : Prop :=
  (∀ (s : ℝ), s^2 = 1 → ∀ p ∈ sphere 1,
    Clasp L (P.tubePoint D s p) (P.sheetPoint D s p) s) ∧
  ∀ x ∈ L 0, ∀ y ∈ L 1, shadow x = shadow y → x 0 = y 0 →
    ∃! z : {s : ℝ // s^2 = 1} × ↥(sphere 1),
      x = P.tubePoint D z.1.val z.2.val ∧ y = P.sheetPoint D z.1.val z.2.val

namespace Parameters

variable (P : Parameters) (D : Disks)

def threshold : ℝ := (P.a + P.a * cos P.α) / 2

theorem threshold_bounds : P.a * cos P.α < P.threshold ∧ P.threshold < P.a := by
  have h := mul_lt_of_lt_one_right P.a_pos P.cos_lt
  unfold threshold
  constructor <;> linarith

/-- Permitted positions of a moved point in product coordinates. -/
def zone (i : Fin 2) : Region :=
  if i = 0 then {x | P.threshold < |x 0|}
  else {x | |x 0| < P.threshold ∧ shadow x ∉ D.δ 0 '' disk 2}

theorem zone_open (i : Fin 2) : IsOpen (P.zone D i) := by
  have h : Continuous (fun x : V => |x 0|) := (continuous_apply 0).abs
  have k := ((compact_disk 2).image_of_continuousOn
    (D.chart 0).smooth.continuousOn).isClosed
  unfold zone
  split
  · exact isOpen_lt continuous_const h
  · exact (isOpen_lt h continuous_const).inter (k.isOpen_compl.preimage smooth_shadow.continuous)

/-- Ambient support control via the complement of a compact set. -/
def window (i : Fin 2) : Region := (Round.k '' (cap ∩ (P.zone D i)ᶜ))ᶜ

theorem window_open (hc : IsCompact cap) (i : Fin 2) : IsOpen (P.window D i) :=
  (((hc.inter_right (P.zone_open D i).isClosed_compl).image_of_continuousOn
    (Round.k_emb.smooth.continuousOn.mono inter_subset_left)).isClosed).isOpen_compl

theorem window_around (i : Fin 2) : P.joints D i ⊆ P.window D i := by
  have step {s : ℝ} (hs : s^2 = 1) {p : V} (hp : p ∈ sphere 1) :
      (P.central D i ∘ panel s) p ∈ P.window D i := by
    have hδ := (D.chart i).maps (sphere_disk_subset 1 hp)
    have ha : (s*P.a)^2 ≤ 1 := by rw [mul_pow,hs,one_mul]; exact P.a_sq.le
    let z := ray (P.θ i) (s*P.a) (D.δ i p)
    have hz : z ∈ cap := ray_cap hδ ha _
    have he : (P.central D i ∘ panel s) p = Round.k z :=
      P.face_eq _ _ s (sphere_disk_subset 1 hp)
    have h₀ : |z 0| = P.a * |cos (P.θ i)| := by
      change |s*P.a*cos (P.θ i)| = _
      rw [abs_mul,abs_mul,norm_sign hs,one_mul,abs_of_pos P.a_pos]
    have hzone : z ∈ P.zone D i := by
      unfold zone
      split
      · next hi =>
          change P.threshold < |z 0|
          rw [h₀,hi,θ₀,cos_zero,abs_one,mul_one]
          exact P.threshold_bounds.2
      · next hi =>
          have hi' : i = 1 := by omega
          refine ⟨?_,?_⟩
          · rw [h₀,hi',θ₁,abs_of_pos P.cos_pos]
            exact P.threshold_bounds.1
          · rw [show shadow z = D.δ i p from shadow_ray hδ _ _]
            exact fun h => disjoint_left.mp (D.apart hi)
              ⟨p,sphere_disk_subset 1 hp,rfl⟩ h
    rintro ⟨y,⟨hy,hn⟩,e⟩
    exact hn ((Round.k_emb.inj hy hz (e.trans he)) ▸ hzone)
  rintro _ (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
  · exact step (by norm_num) hp
  · exact step (by norm_num) hp

theorem label_unique {s t : ℝ} {p q : V} (hp : p ∈ sphere 1) (hq : q ∈ sphere 1)
    (he : P.tubePoint D s p = P.tubePoint D t q) : s = t ∧ p = q := by
  have hs := congrArg (fun x : V => x 0) he
  change P.tubePoint D s p 0 = P.tubePoint D t q 0 at hs
  rw [(P.tubePoint_coords D s p).1,(P.tubePoint_coords D t q).1] at hs
  have hp' := sphere_disk_subset 1 hp
  have hq' := sphere_disk_subset 1 hq
  have hb := congrArg shadow he
  rw [tubePoint,tubePoint,comp_apply,comp_apply,shadow_ray ((D.chart 0).maps hp'),
    shadow_ray ((D.chart 0).maps hq')] at hb
  exact ⟨mul_right_cancel₀ P.a_pos.ne' (mul_right_cancel₀ P.cos_pos.ne' hs),
    (D.chart 0).inj hp' hq' hb⟩

end Parameters

namespace Rounding

variable {P : Parameters} {D : Disks} (R : Rounding P D)

theorem raw_or_zone (face : bd4 cap = seam) {i : Fin 2} {x : V} (hx : x ∈ R.pattern i)
    (small : closure (R.U i) ⊆ P.window D i) :
    x ∈ P.pattern D i ∨ x ∈ P.zone D i := by
  have hc := inside_subset (R.pattern_inside face i hx)
  by_cases h : Round.k x ∈ closure (R.U i)
  · exact Or.inr (by
      by_contra hn
      exact small h ⟨x,⟨hc,hn⟩,rfl⟩)
  · exact Or.inl ((R.pattern_unchanged face i hc h).mp hx)

theorem second_bound (face : bd4 cap = seam) {y : V} (hy : y ∈ R.pattern 1)
    (small : closure (R.U 1) ⊆ P.window D 1) : |y 0| < P.threshold := by
  have h {s : ℝ} (hs : s^2 = 1) (ht : y ∈ P.punctured D 1 s) :
      |y 0| < P.threshold := by
    obtain ⟨p,_,rfl⟩ := ht
    change |s * P.a * cos P.α| < P.threshold
    rw [abs_mul,abs_mul,norm_sign hs,one_mul,abs_of_pos P.a_pos,abs_of_pos P.cos_pos]
    exact P.threshold_bounds.1
  rcases R.raw_or_zone face hy small with ((hp|hn)|ha)|hz
  · exact h (by norm_num) hp
  · exact h (by norm_num) hn
  · obtain ⟨t,ht,p,_,rfl⟩ := ha
    change |P.a * t * cos P.α| < P.threshold
    rw [abs_mul,abs_mul,abs_of_pos P.a_pos,abs_of_pos P.cos_pos]
    have u := mul_le_of_le_one_right P.a_pos.le (abs_le.mpr ht)
    exact (mul_le_mul_of_nonneg_right u P.cos_pos.le).trans_lt P.threshold_bounds.1
  · exact (show |y 0| < P.threshold ∧ shadow y ∉ D.δ 0 '' disk 2 from hz).1

theorem first_tube (face : bd4 cap = seam) {x : V} (hx : x ∈ R.pattern 0)
    (small : closure (R.U 0) ⊆ P.window D 0) (hl : |x 0| < P.threshold) :
    x ∈ P.annulus D 0 := by
  have h {s : ℝ} (hs : s^2 = 1) (ht : x ∈ P.punctured D 0 s) : False := by
    obtain ⟨p,_,rfl⟩ := ht
    change |s * P.a * cos 0| < P.threshold at hl
    rw [cos_zero,mul_one,abs_mul,norm_sign hs,one_mul,abs_of_pos P.a_pos] at hl
    exact hl.asymm P.threshold_bounds.2
  rcases R.raw_or_zone face hx small with ((hp|hn)|ha)|hz
  · exact False.elim (h (by norm_num) hp)
  · exact False.elim (h (by norm_num) hn)
  · exact ha
  · exact False.elim (hl.asymm hz)

theorem second_sheet (face : bd4 cap = seam) {y : V} (hy : y ∈ R.pattern 1)
    (small : closure (R.U 1) ⊆ P.window D 1) (hb : shadow y ∈ D.δ 0 '' disk 2) :
    ∃ s : ℝ, s^2 = 1 ∧ y = ray P.α (s * P.a) (shadow y) := by
  have h {s : ℝ} (ht : y ∈ P.punctured D 1 s) :
      y = ray P.α (s * P.a) (shadow y) := by
    obtain ⟨p,hp,rfl⟩ := ht
    rw [shadow_ray hp.1]
    rfl
  rcases R.raw_or_zone face hy small with ((hp|hn)|ha)|hz
  · exact ⟨1,by norm_num,h hp⟩
  · exact ⟨-1,by norm_num,h hn⟩
  · obtain ⟨t,_,p,hp,rfl⟩ := ha
    rw [shadow_ray ((D.chart 1).maps (sphere_disk_subset 1 hp))] at hb
    exact False.elim (disjoint_left.mp (D.apart (show (0:Fin 2) ≠ 1 by decide))
      hb ⟨p,sphere_disk_subset 1 hp,rfl⟩)
  · exact False.elim ((show |y 0| < P.threshold ∧ shadow y ∉ D.δ 0 '' disk 2 from hz).2 hb)

theorem exact_clasp (face : bd4 cap = seam)
    (small : ∀ i, closure (R.U i) ⊆ P.window D i) : ExactClasp P D R.pattern := by
  refine ⟨fun _ hs _ hp => R.clasp face hs hp,?_⟩
  intro x hx y hy base coord
  have bound : |x 0| < P.threshold := by rw [coord]; exact R.second_bound face hy (small 1)
  obtain ⟨t,_,p,hp,rfl⟩ := R.first_tube face hx (small 0) bound
  rw [shadow_ray ((D.chart 0).maps (sphere_disk_subset 1 hp))] at base
  obtain ⟨s,hs,he⟩ := R.second_sheet face hy (small 1) ⟨p,sphere_disk_subset 1 hp,base⟩
  rw [← base] at he
  change P.a * t * cos 0 = y 0 at coord
  rw [cos_zero,mul_one,he] at coord
  have h₀ : P.a * t = P.a * (s * cos P.α) := by
    change P.a * t = s*P.a*cos P.α at coord
    rw [coord]
    ring
  have h₁ : ray (P.θ 0) (P.a * t) (D.δ 0 p) = P.tubePoint D s p := by
    rw [h₀]
    rfl
  refine ⟨(⟨s,hs⟩,⟨p,hp⟩),⟨h₁,he⟩,?_⟩
  rintro ⟨⟨s',_⟩,⟨p',hp'⟩⟩ ⟨e,_⟩
  obtain ⟨a,b⟩ := P.label_unique D hp' hp (e.symm.trans h₁)
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

end Rounding

/-- Any requested neighborhoods admit smaller rounding supports with
exactly the two prescribed circles of inter-component crossings. -/
theorem Parameters.rounding_exact (P : Parameters) (D : Disks)
    (std : HandleFacts) (shapes : LinkShapes) (T : Straightening)
    (W : Fin 2 → Region) (hw : ∀ i, IsOpen (W i)) (hj : ∀ i, P.joints D i ⊆ W i) :
    ∃ R : Rounding P D, (∀ i, closure (R.U i) ⊆ W i) ∧ ExactClasp P D R.pattern := by
  obtain ⟨R,hR⟩ := P.rounding_within D std shapes.capFace T (fun i => W i ∩ P.window D i)
    (fun i => (hw i).inter (P.window_open D shapes.capCompact i))
    (fun i => subset_inter (hj i) (P.window_around D i))
  exact ⟨R,fun i => (hR i).trans inter_subset_left,
    R.exact_clasp shapes.capFace (fun i => (hR i).trans inter_subset_right)⟩

theorem bing_double_exact {M : Four} {K : Tubed M}
    (A : TheoremAInputs) (Q : PatternInputs) (T : Straightening)
    (h : Hypothesis11 K) (P : Parameters) (D : Disks)
    (W : Fin 2 → Region) (hw : ∀ i, IsOpen (W i)) (hj : ∀ i, P.joints D i ⊆ W i) :
    ∃ R : Rounding P D, (∀ i, closure (R.U i) ⊆ W i) ∧
      ExactClasp P D R.pattern ∧ (∀ i, IsEmb realProjection (R.pattern i) (plane 4)) ∧
      ExoticBrunnian (R.double K) R.surface := by
  obtain ⟨R,hR,he⟩ := P.rounding_exact D A.recognition.std A.recognition.shapes T W hw hj
  exact ⟨R,hR,he,R.projection_emb A.recognition.shapes.capFace,R.brunnian A Q h⟩

end Brunnian.Bing

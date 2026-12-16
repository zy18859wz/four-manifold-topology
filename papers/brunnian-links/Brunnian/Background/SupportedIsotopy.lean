module

public import Brunnian.Background.Extension
public import Brunnian.Background.Tubes
public import Brunnian.Partner.Models
public import Brunnian.Relative.Moving
public import Brunnian.Relative.Systems

/-!
# Supported isotopy extension, including boundary

One classical input handles interior tracks, tracks stationary near any
non-neat points, and neat tracks with a moving boundary. The track of
the support must lie in the prescribed ambient open set.

See Hirsch, Differential Topology, Chapter 8 §1, and Benedetti, Lectures
on Differential Topology, §7.1, Remarks 7.3. In the velocity-field proof,
the extension is zero near stationary parts, ordinary on interior pieces
and tangent to the ambient boundary in adapted transverse charts. A cutoff
near the compact moving track gives the asserted support.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

namespace Extension

/-- There is an open source neighborhood fixed throughout the isotopy. -/
def Stationary (A : Region) (f : ℝ × V → V) (x : V) : Prop :=
  ∃ O : Region, IsOpen O ∧ x ∈ O ∧
    ∀ t ∈ Times, ∀ y ∈ A ∩ O, f (t,y) = f (0,y)

/-- A one-sided, coordinate-independent test for transversality to a
smooth boundary B. An inward curve gives nonzero derivative against some
scalar function vanishing on B. Only the germs at 0 and f x matter. -/
def Transverse (A B : Region) (f : V → V) (x : V) : Prop :=
  ∃ (γ : ℝ → V) (r : V → ℝ) (d : ℝ), γ 0 = x ∧ DifferentiableAt ℝ γ 0 ∧
    MapsTo γ Times A ∧ DifferentiableAt ℝ r (f x) ∧ (∀ y ∈ B, r y = 0) ∧
    d ≠ 0 ∧ HasDerivWithinAt (fun s => r (f (γ s))) d Times 0

/-- At a moving boundary point the source edge maps locally into the
target edge, and an inward derivative is transverse at every time. -/
def NeatAt (A E B : Region) (f : ℝ × V → V) (x : V) : Prop :=
  x ∈ E ∧ (∃ O : Region, IsOpen O ∧ x ∈ O ∧
    ∀ t ∈ Times, MapsTo (fun y => f (t,y)) (E ∩ O) B) ∧
  ∀ t ∈ Times, Transverse A B (fun y => f (t,y)) x

end Extension

/-- Smooth isotopy extension for a finite disjoint union of compact
sources in a manifold with boundary, with support in U. The moving
part consists of interior points and neat boundary points. No boundary
condition is imposed at stationary source neighborhoods. -/
def SupportedIsotopyExtension : Prop :=
  ∀ {m n : ℕ} {A : Body m} {X : Body n}, A.Compact →
    ∀ {U : Region}, IsOpen U → ∀ {ι : Type} [Finite ι] {F : ι → ℝ × V → V},
    (∀ i, SmoothOn (F i) (TrackSpace A.pts)) →
    (∀ t ∈ Times, Curve.System A.pts X.pts (Curve.atTime F t)) →
    (∀ i, ∀ x ∈ A.pts, Extension.Stationary A.pts (F i) x ∨
      ((∀ t ∈ Times, F i (t,x) ∈ U) ∧
       ((∀ t ∈ Times, F i (t,x) ∈ inside n X.pts) ∨
        Extension.NeatAt A.pts (edge m A.pts) (edge n X.pts) (F i) x))) →
    ∃ C : Region, IsCompact C ∧ C ⊆ X.pts ∩ U ∧
      ∃ H : Motion true X.pts (X.pts \ C),
        ∀ t ∈ Times, ∀ i, ∀ x ∈ A.pts,
          H.F (t,Curve.atTime F 0 i x) = (t,Curve.atTime F t i x)

theorem SupportedIsotopyExtension.interior (P : SupportedIsotopyExtension) :
    SupportedExtension := by
  intro m n A X ca U hu ι inst F smooth e
  obtain ⟨W,hw,ew⟩ := Partner.relative_inside Subset.rfl X.manifold
  have sys (t) (ht : t ∈ Times) : Curve.System A.pts X.pts (Curve.atTime F t) :=
    ⟨fun i => Partner.emb_target ((e t ht).emb i)
      (inter_subset_left.trans inside_subset),(e t ht).disjoint⟩
  obtain ⟨C,hc,sub,H,act⟩ := P ca (hw.inter hu) smooth sys (fun i x hx =>
    Or.inr ⟨fun t ht => ⟨(ew.le (((e t ht).emb i).maps hx).1).2,(((e t ht).emb i).maps hx).2⟩,
      Or.inl (fun t ht => (((e t ht).emb i).maps hx).1)⟩)
  exact ⟨C,hc,by rw [ew,inter_assoc]; exact sub,H,act⟩

namespace Relative

theorem curved_model : ∃ A : Body 2, A.pts = curved ∧ A.Compact := by
  obtain ⟨B,hB⟩ := body_of_path (manifold_disk (n := 2) (by decide) (by decide))
    (SphericalCharts.path_disk _)
  obtain ⟨A,hA⟩ := Partner.model_image
    (X := B) (f := KnotUnits.Stereo.ball 1) (R := curved) (by rw [hB]; exact small_chart)
  refine ⟨A,hA,?_⟩
  rw [Body.Compact,hA,← small_chart.image]
  exact (compact_disk 2).image_of_continuousOn small_chart.smooth.continuousOn

theorem face_extension (P : SupportedIsotopyExtension) : FaceExtension := by
  intro ι inst X F smooth emb disj inside' fixed
  obtain ⟨A,hA,ca⟩ := curved_model
  obtain ⟨W,hw,ew⟩ := Partner.relative_inside Subset.rfl X.manifold
  have q := P (X := X) ca hw (F := F)
  rw [hA] at q
  obtain ⟨δ,hd,fix⟩ := fixed
  obtain ⟨C,_,sub,H,act⟩ := q smooth (fun t ht => ⟨emb t ht,disj t ht⟩) (by
    intro i x hx
    by_cases h : x 2 < δ
    · exact Or.inl ⟨{x : V | x 2 < δ},isOpen_lt (continuous_apply _) continuous_const,h,
        fun t ht y hy => fix t ht i y hy.1 (le_of_lt hy.2)⟩
    have pos : 0 < x 2 := hd.trans_le (le_of_not_gt h)
    exact Or.inr ⟨fun t ht => (ew.le (inside' t ht i x hx pos)).2,
      Or.inl (fun t ht => inside' t ht i x hx pos)⟩)
  have bd : bd4 X.pts ⊆ X.pts \ C :=
    fun _ hx => ⟨hx.1,fun hc => hx.2 (ew.ge (sub hc))⟩
  exact ⟨H.relax bd,fun i x hx => congrArg Prod.snd (act 1 (right_mem_Icc.mpr zero_le_one) i x hx)⟩

/-- An explicit inward curve from an equatorial point of the model disk. -/
def inward (x : V) (s : ℝ) : V := fun i => if i = 2 then s else √(1-s^2) * x i

theorem inward_zero {x : V} (hx : x 2 = 0) : inward x 0 = x := by
  funext i
  by_cases h : i = 2 <;> simp [inward,h,hx]

theorem inward_diff (x : V) : DifferentiableAt ℝ (inward x) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  unfold inward
  by_cases h : i = 2
  · simp only [h,↓reduceIte]
    exact differentiableAt_id
  simp only [h,↓reduceIte]
  exact (DifferentiableAt.sqrt (by fun_prop) (by norm_num)).mul_const _

theorem inward_curved {x : V} (hx : x ∈ curved) (h : x 2 = 0) :
    MapsTo (inward x) Times curved := by
  intro s hs
  refine ⟨⟨fun i hi => ?_,?_⟩,by simpa [inward] using hs.1⟩
  · simp [inward,show i ≠ 2 by omega,hx.1.1 i hi]
  have e : squareSum 0 3 x = 1 := hx.1.2
  rw [squareSum03,h] at e
  change squareSum 0 3 (inward x s) = 1
  rw [squareSum03]
  change (√(1-s^2) * x 0)^2 + (√(1-s^2) * x 1)^2 + s^2 = 1
  rw [mul_pow,mul_pow,Real.sq_sqrt (by nlinarith [hs.1,hs.2])]
  linear_combination (1-s^2) * e

theorem transverse_height {x : V} (hx : x ∈ curved) (h : x 2 = 0)
    {f : V → V} {c : ℝ} (hc : 0 < c) (e : ∀ y ∈ curved, f y 2 = c * y 2) :
    Extension.Transverse curved (edge 4 plus) f x := by
  refine ⟨inward x,fun y => y 2,c,inward_zero h,inward_diff _,inward_curved hx h,
    by fun_prop,fun _ hy => (equator_iff.mp ((boundary_plus standard_disks).le hy)).2,
    hc.ne',?_⟩
  have d : HasDerivAt (fun s : ℝ => c*s) c 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have a (s : ℝ) (hs : s ∈ Times) : f (inward x s) 2 = c*s :=
    e _ (inward_curved hx h hs)
  exact d.hasDerivWithinAt.congr a (a 0 (left_mem_Icc.mpr zero_le_one))

theorem neat_extension (P : SupportedIsotopyExtension) : NeatExtension := by
  intro ι inst F smooth emb disj height
  obtain ⟨A,hA,ca⟩ := curved_model
  obtain ⟨X,hX⟩ := plus_model standard_disks
  have q := P (X := X) ca isOpen_univ (F := F)
  rw [hA,hX] at q
  obtain ⟨C,_,_,H,act⟩ := q smooth (fun t ht => ⟨emb t ht,disj t ht⟩) (by
    intro i x hx
    refine Or.inr ⟨fun _ _ => mem_univ _,?_⟩
    rcases hx.2.eq_or_lt with h|h
    · refine Or.inr ⟨(curved_edge standard_disks).ge ⟨hx,curved_subset hx,h.symm⟩,
        ⟨univ,isOpen_univ,mem_univ _,?_⟩,?_⟩
      · intro t ht y hy
        obtain ⟨c,_,he⟩ := height t ht i
        have g := (curved_edge standard_disks).le hy.1
        apply (boundary_plus standard_disks).ge
        exact equator_iff.mpr ⟨plus_sub ((emb t ht i).maps g.1),by
          simpa only [g.2.2,mul_zero] using he _ g.1⟩
      · intro t ht
        obtain ⟨c,hc,he⟩ := height t ht i
        exact transverse_height hx h.symm hc he
    · left
      intro t ht
      obtain ⟨c,hc,he⟩ := height t ht i
      exact plus_inside standard_disks (plus_sub ((emb t ht i).maps hx))
        (by rw [he _ hx]; exact mul_pos hc h))
  exact ⟨H.relax (empty_subset _),fun i x hx =>
    congrArg Prod.snd (act 1 (right_mem_Icc.mpr zero_le_one) i x hx)⟩

end Relative
end Brunnian

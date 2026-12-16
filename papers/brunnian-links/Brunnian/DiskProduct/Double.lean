module

public import Brunnian.DiskProduct.Groups

/-!
# Doubling along the exterior of the boundary link

A realization of the double consists of two closed copies of X × D²
with their intersection specified pointwise. The continuous fold is
constructed using the closed embeddings. The loop deformation from
the previous calculation respects the gluing, even if the original
loop switches halves infinitely often.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function FundamentalGroup Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X}

structure Double (B : Set X) (Y : Type) [TopologicalSpace Y] where
  north : C(X × Disk,Y)
  south : C(X × Disk,Y)
  nn : IsClosedEmbedding north
  ss : IsClosedEmbedding south
  cover : ∀ y, y ∈ range north ∨ y ∈ range south
  glue : ∀ p q, north p = south q ↔ p = q ∧ (p.1 ∈ B ∨ ‖p.2.val‖ = 1)

theorem inj_of_retraction (i : C(X,Y)) (r : C(Y,X)) (h : LeftInverse r i) (x : X) :
    Injective (map i x) := by
  have inj : Injective (map (r.comp i) x) := by
    rw [show r.comp i = ContinuousMap.id X from ContinuousMap.ext h]
    have e : ⇑(map (ContinuousMap.id X) x) = id := by
      funext g
      obtain ⟨p,rfl⟩ := represent g
      rfl
    rw [e]
    exact injective_id
  intro g k q
  apply inj
  rw [← composite,← composite,q]

namespace Double

variable (D : Double B Y)

def swap : Double B Y where
  north := D.south
  south := D.north
  nn := D.ss
  ss := D.nn
  cover y := (D.cover y).symm
  glue p q := by
    rw [eq_comm,D.glue]
    exact ⟨fun ⟨e,h⟩ => ⟨e.symm,e ▸ h⟩,fun ⟨e,h⟩ => ⟨e.symm,e ▸ h⟩⟩

theorem fold_exists : ∃ r : C(Y,X × Disk), LeftInverse r D.north ∧ LeftInverse r D.south := by
  have h (y : Y) : ∃ p : X × Disk, D.north p = y ∨ D.south p = y := by
    rcases D.cover y with ⟨p,hp⟩|⟨p,hp⟩
    · exact ⟨p,Or.inl hp⟩
    · exact ⟨p,Or.inr hp⟩
  choose f hf using h
  have n : LeftInverse f D.north := by
    intro p
    rcases hf (D.north p) with e|e
    · exact D.nn.injective e
    · exact ((D.glue _ _).mp e.symm).1.symm
  have s : LeftInverse f D.south := by
    intro p
    rcases hf (D.south p) with e|e
    · exact ((D.glue _ _).mp e).1
    · exact D.ss.injective e
  have c : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro U u
    have e : f ⁻¹' U = D.north '' U ∪ D.south '' U := by
      ext y
      constructor
      · intro hy
        exact (hf y).imp (fun a => ⟨_,hy,a⟩) (fun a => ⟨_,hy,a⟩)
      · rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
        · exact show f (D.north p) ∈ U by rw [n p]; exact hp
        · exact show f (D.south p) ∈ U by rw [s p]; exact hp
    rw [e]
    exact (D.nn.isClosedMap _ u).union (D.ss.isClosedMap _ u)
  exact ⟨⟨f,c⟩,n,s⟩

theorem overlap {r : C(Y,X × Disk)} (nr : LeftInverse r D.north)
    {y : Y} (n : y ∈ range D.north) (s : y ∈ range D.south) :
    (r y).1 ∈ B ∨ ‖(r y).2.val‖ = 1 := by
  obtain ⟨p,rfl⟩ := n
  obtain ⟨q,e⟩ := s
  rw [nr p]
  exact ((D.glue _ _).mp e.symm).2

/-- Paste any continuous deformation of the folded loop that preserves
the common subset. The resulting deformation stays in the original half
at every parameter where the half is uniquely determined. -/
theorem lift_square (p : C(I,Y)) (F : C(I × I,X × Disk))
    (glue : ∀ t, p t ∈ range D.north → p t ∈ range D.south →
      ∀ s, (F (s,t)).1 ∈ B ∨ ‖(F (s,t)).2.val‖ = 1) :
    ∃ H : C(I × I,Y),
      (∀ t, p t ∈ range D.north → ∀ s, H (s,t) = D.north (F (s,t))) ∧
      (∀ t, p t ∈ range D.south → ∀ s, H (s,t) = D.south (F (s,t))) := by
  classical
  let A : Set (I × I) := (p ∘ Prod.snd) ⁻¹' range D.north
  let C : Set (I × I) := (p ∘ Prod.snd) ⁻¹' range D.south
  let f (z : I × I) := if z ∈ A then D.north (F z) else D.south (F z)
  have ef : EqOn f (D.north ∘ F) A := fun _ h => ite_eq_left h
  have eg : EqOn f (D.south ∘ F) C := by
    intro z hz
    by_cases h : z ∈ A
    · exact (ef h).trans ((D.glue _ _).mpr ⟨rfl,glue z.2 h hz z.1⟩)
    · exact ite_eq_right h
  have u : A ∪ C = univ := eq_univ_of_forall fun z => D.cover (p z.2)
  have c : Continuous f := by
    rw [← continuousOn_univ,← u]
    exact ((D.north.continuous.comp F.continuous).continuousOn.congr ef).union_of_isClosed
      ((D.south.continuous.comp F.continuous).continuousOn.congr eg)
      (D.nn.isClosed_range.preimage (p.continuous.comp continuous_snd))
      (D.ss.isClosed_range.preimage (p.continuous.comp continuous_snd))
  exact ⟨⟨f,c⟩,fun t h s => ef (show (s,t) ∈ A from h),fun t h s =>
    eg (show (s,t) ∈ C from h)⟩

/-- A based loop whose basepoint is in the common S¹-face can be
homotoped onto that face. Neither a collar nor finitely many switches
between the two halves is required. -/
theorem push_loop (x : X) (c : Circle)
    (p : Path (D.north (x,edge c)) (D.north (x,edge c))) :
    ∃ q : Path (x,edge c) (x,edge c), (∀ t, ‖(q t).2.val‖ = 1) ∧
      p.Homotopic (q.map D.north.continuous) := by
  obtain ⟨r,nr,sr⟩ := D.fold_exists
  let f : C(I,X × Disk) := r.comp p.toContinuousMap
  have endpt (t : I) (e : p t = D.north (x,edge c)) : f t = (x,edge c) :=
    (congrArg r e).trans (nr _)
  obtain ⟨g,eq⟩ := circle_extension (fun t => (f t).2.val) f.continuous.snd.subtype_val
  have edge_eq (t : I) (h : ‖(f t).2.val‖ = 1) : edge (g t) = (f t).2 :=
    Subtype.ext (eq t h)
  have fixed (t : I) (e : p t = D.north (x,edge c)) :
      (f t).1 = x ∧ edge (g t) = edge c := by
    have h := endpt t e
    exact ⟨congrArg Prod.fst h,(edge_eq t (by rw [h]; exact Circle.norm_coe c)).trans
      (congrArg Prod.snd h)⟩
  let q : Path (x,edge c) (x,edge c) :=
    ⟨⟨fun t => ((f t).1,edge (g t)),f.continuous.fst.prodMk (edge.continuous.comp g.continuous)⟩,
     Prod.ext (fixed 0 p.source).1 (fixed 0 p.source).2,
     Prod.ext (fixed 1 p.target).1 (fixed 1 p.target).2⟩
  let F : C(I × I,X × Disk) := by
    refine ⟨fun z => ((f z.2).1,segment z.1 (f z.2).2 (edge (g z.2))),
      (f.continuous.comp continuous_snd).fst.prodMk ?_⟩
    apply Continuous.subtype_mk
    fun_prop
  have glue (t : I) (n : p t ∈ range D.north) (s : p t ∈ range D.south) (u : I) :
      (F (u,t)).1 ∈ B ∨ ‖(F (u,t)).2.val‖ = 1 := by
    rcases (show (f t).1 ∈ B ∨ ‖(f t).2.val‖ = 1 from D.overlap nr n s) with w|w
    · exact Or.inl w
    · right
      change ‖(segment u (f t).2 (edge (g t))).val‖ = 1
      rw [edge_eq t w,segment_same,w]
  obtain ⟨H,hn,hs⟩ := D.lift_square p.toContinuousMap F glue
  have h₀ (t : I) : H (0,t) = p t := by
    have a : F (0,t) = r (p t) := Prod.ext rfl (segment_zero _ _)
    rcases D.cover (p t) with n|s
    · rw [hn t n,a]
      obtain ⟨z,hz⟩ := n
      rw [← hz,nr z]
    · rw [hs t s,a]
      obtain ⟨z,hz⟩ := s
      rw [← hz,sr z]
  have h₁ (t : I) : H (1,t) = D.north (q t) := by
    have a : F (1,t) = q t := Prod.ext rfl (segment_one _ _)
    rcases D.cover (p t) with n|s
    · rw [hn t n,a]
    · rw [hs t s,a]
      exact ((D.glue _ _).mpr ⟨rfl,Or.inr (Circle.norm_coe (g t))⟩).symm
  refine ⟨q,fun t => Circle.norm_coe (g t),⟨⟨⟨H,h₀,h₁⟩,?_⟩⟩⟩
  intro u t ht
  have e : p t = D.north (x,edge c) := by rcases ht with h|h <;> subst t <;> simp
  have a : F (u,t) = (x,edge c) := by
    change ((f t).1,segment u (f t).2 (edge (g t))) = _
    rw [endpt t e,(fixed t e).2,segment_same]
  change H (u,t) = p t
  rw [hn t ⟨(x,edge c),e.symm⟩,a,e]

theorem north_iso (x : X) (c : Circle) :
    Bijective (map D.north (x,edge c)) := by
  obtain ⟨r,nr,_⟩ := D.fold_exists
  refine ⟨inj_of_retraction _ r nr _,fun g => ?_⟩
  obtain ⟨p,rfl⟩ := represent g
  obtain ⟨q,_,h⟩ := D.push_loop x c p
  exact ⟨cls q,CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr h).symm⟩

theorem both_iso (x : X) (c : Circle) :
    Bijective (map D.north (x,edge c)) ∧ Bijective (map D.south (x,edge c)) :=
  ⟨D.north_iso x c,D.swap.north_iso x c⟩

end Double
end Brunnian.DiskProduct

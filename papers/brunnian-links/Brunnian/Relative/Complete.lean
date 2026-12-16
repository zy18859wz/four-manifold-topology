module

public import Brunnian.Relative.GivenCompanion
public import Brunnian.Relative.ExteriorIndependence
public import Brunnian.Background.SupportedIsotopy
public import Brunnian.Disk.Main

/-!
# Corollary 4.5 with one fixed construction and both capping maps

For all positive exponent tuples we use a single source unlink, disk
exterior, meridian system and motion of the input knot. Every cap can
be read in either of two fixed coordinate systems. The first realizes
the literal inclusion of disk exteriors into compact sphere exteriors.
The second uses the original unmoved knot. We exhibit a single disk
basis compatible with the meridians in both systems.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

namespace Relative

/-- All relative exterior comparisons are proved for the tubes used
here. The only extra input beyond the spectrum bundle in this
projection is supported isotopy extension. -/
theorem standard_relative (P : SpectrumInputs) (G : SupportedIsotopyExtension) : Inputs :=
  ⟨⟨P.links.recognition,standard_disks,standard_tubed_models,
     P.links.satellite.disks,P.restriction.motion,P.restriction.dimension,
     P.restriction.position⟩,⟨standard_disk_collars,standard_corner_rounding⟩,
    P.links.satellite.top,P.links.avoidance.motion,face_extension G,
    P.links.essential⟩

namespace Uniform

variable {m : ℕ} {Δ : Fin m → Region} {c : StandardChart Δ} {M : Four} {K J : Tubed M}
    {p q : Fin m → ℕ} {H : Motion true (sphere 4) ∅} {Z : Four}
    {U D E : LinkData (Fin m)} {T : Pattern c}

/-- Both maps of a disk exterior into the capped complements realize
the same exact spectrum in a single meridian basis. -/
def CommonBasis (H : Motion true (sphere 4) ∅) (Z : Four)
    (D E : LinkData (Fin m)) (p : Fin m → ℕ) : Prop :=
  ∃ (i : Emb Z D.O) (j : Emb Z E.O) (b : FreeGroup (Fin m) ≃* Z.π),
    i.f = id ∧ j.f = backMap H ∧ Bijective i.π ∧ Bijective j.π ∧ ExactSpectrum Z b p ∧
    ∀ k, Meridian D.O (D.u k) (i.π (b (FreeGroup.of k))) ∧
      Meridian E.O (E.u k) (j.π (b (FreeGroup.of k)))

theorem CommonBasis.formula (b : CommonBasis H Z D E p)
    (j : Emb Z E.O) (hj : j.f = backMap H) (bj : Bijective j.π)
    (μ : Fin m → Z.π) (hm : ∀ i, Meridian E.O (E.u i) (j.π (μ i))) :
    cyclicSurgery Z = divisorPairs (fun i => Group.Abelianization.of (μ i)) p := by
  obtain ⟨_,k,a,_,hk,_,_,hx,hb⟩ := b
  refine hx.formula.trans ?_
  have eq (i : Fin m) : signedClass (homologyBasis a i) =
      signedClass (Group.Abelianization.of (μ i)) := by
    apply signedClass_eq_iff.mpr
    apply (Signed.map_iff (j.equiv bj).abelianizationCongr).mp
    change Signed (j.hOne (homologyBasis a i)) _
    rw [Emb.hOne_ext j k (by rw [hj,hk]; exact fun _ _ => rfl)]
    exact (hb i).2.homology_signed (hm i)
  ext z
  simp only [divisorPairs,mem_ofPred_eq,eq]

theorem Returned.common_basis {w : FreeGroup (Fin m)}
    {S : Satellite J w U D} {R : Satellite K w U E} (r : Returned H S R)
    (d : Display Z D p) : CommonBasis H Z D E p := by
  have a : IsDiff (backMap H) D.O.pts E.O.pts := by
    rw [D.open_eq,E.open_eq]
    apply (back_diff H).toIsEmb.on_image sdiff_subset
    rw [(back_diff H).inj.image_sdiff_subset D.union_sub,(back_diff H).image,image_iUnion]
    exact congrArg (sphere 4 \ ·) (iUnion_congr fun i => (r.link i).symm)
  let f := Emb.ofMap D.O E.O a.toIsEmb
  obtain ⟨i,b,hi,bi,hx,m⟩ := d.marked
  refine ⟨i,f.comp i,b,hi,?_,bi,(f.bijective a).comp bi,hx,
    fun k => ⟨m k,((m k).map f).congr ?_⟩⟩
  · change backMap H ∘ i.f = _
    rw [hi,comp_id]
  · intro x hx
    change backMap H (D.u k x) = E.u k x
    rw [← r.tubes k (seam_subset_cap hx)]
    exact back_left H (E.tubes.maps k (seam_subset_cap hx))

/-- Data for a single tuple, with both systems of ball charts and the
same axis map. The motion, charts and source pattern are fixed parameters. -/
structure DoubleMember (T : Pattern c) (H : Motion true (sphere 4) ∅)
    (p : Fin m → ℕ) (Z : Four) (S : Satellite J (axisWord p) T.U D)
    (R : Satellite K (axisWord p) T.U E) : Prop where
  replacement : T.Replacement S Z
  moved : Realization K c p J T.U D Z
  returned : Returned H S R
  basis : R.b = T.b
  tube : IsEmb R.t handle (int4 T.A.pts)
  axis : Represents T.A R.t (T.a (axisWord p))
  cap : (original H (c.double standard_disks)).capWith Δ (c.cut D) = E.L
  exterior : ∃ j : Emb Z E.X, j.f = backMap H ∧ Bijective j.π ∧
    j.f '' Z.pts ⊆ int4 E.X.pts ∧ K.ext.pts ⊆ j.f '' int4 Z.pts
  marked : CommonBasis H Z D E p
  interior : ∀ {I : Four}, I.pts = int4 Z.pts → CommonBasis H I D E p

theorem DoubleMember.different {Z' : Four} {D' E' : LinkData (Fin m)}
    {S : Satellite J (axisWord p) T.U D} {R : Satellite K (axisWord p) T.U E}
    {S' : Satellite J (axisWord q) T.U D'} {R' : Satellite K (axisWord q) T.U E'}
    (a : DoubleMember T H p Z S R) (b : DoubleMember T H q Z' S' R')
    (P : SpectrumInputs) (h : Hypothesis11 K) (hm : 2 ≤ m)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (ne : ¬∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i) :
    DifferentDisks (c.cut D) (c.cut D') Z Z' ∧ Different D D' ∧ Different E E' :=
  ⟨a.moved.spectra.distinct b.moved.spectra P.links.recognition.product hp hq ne
     a.moved.disk b.moved.disk,
   theorem_B_distinct P hm hp hq a.moved.companion b.moved.companion S S' ne,
   theorem_B_distinct P hm hp hq h h R R' ne⟩

/-- A single choice before quantifying over every positive tuple. -/
theorem all_tuples (P : SpectrumInputs) (G : SupportedIsotopyExtension)
    (Q : Disks.Parametrized) (h : Hypothesis11 K) (hm : 2 ≤ m) (c : StandardChart Δ) :
    ∃ (T : Pattern c) (J : Tubed M) (H : Motion true (sphere 4) ∅),
      J.tube = H.last ∘ K.tube ∧ Hypothesis11 J ∧
      ∀ p : Fin m → ℕ, (∀ i, 0 < p i) →
        ∃ (D E : LinkData (Fin m)) (Z : Four)
          (S : Satellite J (axisWord p) T.U D) (R : Satellite K (axisWord p) T.U E),
          DoubleMember T H p Z S R := by
  let A := standard_relative P G
  obtain ⟨T⟩ := fixed_pattern A c
  obtain ⟨J,H,move,hj,fit⟩ := set_companion (Disks.standard_signs Q) h T.pos T.small
  refine ⟨T,J,H,move,hj,?_⟩
  intro p hp
  obtain ⟨D,Z,S,a,b⟩ := T.member P A Q hj fit H move hm hp
  obtain ⟨E,R,r⟩ := return_satellite H A.axis h move S a.position
  obtain ⟨i,hi,bi,e⟩ := b.inclusion
  refine ⟨D,E,Z,S,R,a,b,r,r.basis.trans a.basis,?_,?_,?_,
    r.disk_exterior i hi bi e b.inside,r.common_basis b.spectra.compact,
    fun he => r.common_basis (b.spectra.interior he)⟩
  · rw [r.axis]
    exact a.tube
  · rw [r.axis]
    exact a.axis
  · funext k
    rw [original_cap,b.cap,r.link]

end Uniform
end Relative

open Relative Relative.Uniform

/-- Corollary 4.5 for arbitrary parallel disk systems, retaining both
the literal inclusion and the literal satellite for the supplied K.
All markings, ambient motion and capping charts are fixed globally. -/
theorem corollary_4_5_full {m : ℕ} {M : Four} {K : Tubed M} {Δ : Fin m → Region}
    (P : SpectrumInputs) (G : SupportedIsotopyExtension) (Q : Disks.Parametrized)
    (h : Hypothesis11 K) (hm : 2 ≤ m) (d : ParallelDisks Δ) :
    ∃ (c : StandardChart Δ) (T : Pattern c) (J : Tubed M) (H : Motion true (sphere 4) ∅)
      (D E : ℕ → LinkData (Fin m)) (Z : ℕ → Four)
      (S : ∀ n, Satellite J (axisWord (axisFamily m n)) T.U (D n))
      (R : ∀ n, Satellite K (axisWord (axisFamily m n)) T.U (E n)),
      J.tube = H.last ∘ K.tube ∧ Hypothesis11 J ∧
      (∀ n, DoubleMember T H (axisFamily m n) (Z n) (S n) (R n)) ∧
      SphereFamily D (fun _ => T.U) ∧ SphereFamily E (fun _ => T.U) ∧
      DiskFamily Δ (fun n => c.cut (D n)) Z := by
  obtain ⟨c⟩ := d.standard (neat_extension G)
  obtain ⟨T,J,H,move,hj,all⟩ := all_tuples P G Q h hm c
  choose D E Z S R f using fun n => all (axisFamily m n) (axisFamily_pos m n)
  have sf := sphere_family P hm (K := fun _ => J) (fun _ => hj) S
  refine ⟨c,T,J,H,D,E,Z,S,R,move,hj,f,sf,sphere_family P hm (K := fun _ => K) (fun _ => h) R,
    fun n => (f n).moved.disk,?_,c.double standard_disks,D,(fun _ => T.U),
    fun n => (f n).moved.cap standard_disks,sf,fun n => (f n).moved.spectra⟩
  intro i j hij
  have ne : ¬∃ σ : Equiv.Perm (Fin m), ∀ k, axisFamily m j (σ k) = axisFamily m i k := by
    rintro ⟨σ,e⟩
    exact hij (axisFamily_eq_of_perm hm σ e)
  exact ((f i).different (f j) P h hm (axisFamily_pos m _) (axisFamily_pos m _) ne).1

end Brunnian

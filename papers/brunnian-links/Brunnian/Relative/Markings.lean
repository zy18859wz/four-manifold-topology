module

public import Brunnian.Relative.Position
public import Brunnian.Relative.StandardAxis
public import Brunnian.Relative.Family
public import Brunnian.Satellite.CompactMap

/-!
# The marked construction in the fixed double

Keep the input two-knot, the isotopy moving its chosen tube, the positive
satellite identification, and the literal inclusion of the rounded disk
exterior into the compact exterior of the capped sphere link. We choose
smaller spherical tubes after making the disk exterior.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits
namespace Relative

variable {m : ℕ} {p : Fin m → ℕ} {M : Four} {K : Tubed M}
    {Δ : Fin m → Region} {c : StandardChart Δ}

/-- Extra data retained for one member of the relative family. -/
structure Realization (K : Tubed M) (c : StandardChart Δ)
    (p : Fin m → ℕ) (J : Tubed M) (U D : LinkData (Fin m)) (Z : Four) : Prop where
  companion : Hypothesis11 J
  motion : ∃ H : Motion true (sphere 4) ∅, J.tube = H.last ∘ K.tube
  satellite : ∃ S : Satellite J (axisWord p) U D, InFront c S ∧ S.Positive ∧
    ∃ (A : Four) (j : Emb A U.O) (b : FreeGroup (Fin m) ≃* A.π),
      DiskExterior Δ A ∧ A.Compact ∧ j.f = id ∧ Bijective j.π ∧
      IsEmb S.t handle (int4 A.pts) ∧ Represents A S.t (b (axisWord p)) ∧
      ∀ i, Meridian U.O (U.u i) (j.π (b (FreeGroup.of i)))
  disk : DiskConclusion Δ (c.cut D) Z
  cap : ∀ d : DiskFacts, (c.double d).capWith Δ (c.cut D) = D.L
  inside : J.ext.pts ⊆ int4 Z.pts
  inclusion : ∃ k : Emb Z D.X, k.f = id ∧ Bijective k.π ∧ Z.pts ⊆ int4 D.X.pts
  spectra : DiskSpectra Z D p

theorem realize_member (P : SpectrumInputs) (R : Inputs) (signs : DiskSigns)
    (h : Hypothesis11 K) (c : StandardChart Δ) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) :
    ∃ (J : Tubed M) (U D : LinkData (Fin m)) (Z : Four), Realization K c p J U D Z := by
  obtain ⟨J,U,D,S,H,hK,hJ,pos,positive⟩ := Align.in_front R.axis signs c h (axisWord p)
  obtain ⟨Z,j,disk,_,hj,bj,inside⟩ := pos.conclusion R hJ (.axis hm hp)
  obtain ⟨U',D',S',k,hU,hD,ht,hf,hk,bk,fits⟩ :=
    S.include_compact R.axis.axis j hj bj disk.compact
  have pos' : InFront c S' := by
    refine ⟨hU.trans pos.source,?_,?_⟩
    · rw [ht]
      exact pos.north
    · rw [hf]
      exact pos.fixed
  have p' : S'.Positive := by
    unfold Satellite.Positive
    rw [ht,hf]
    exact positive
  have eq : c.cut D' = c.cut D := by unfold StandardChart.cut upper; rw [hD]
  obtain ⟨a,ha,ba⟩ := D'.in_open R.axis.recognition.link R.axis.recognition.shapes.capFace
  have h' : (a.comp k).f = id := by change a.f ∘ k.f = _; rw [ha,hk,id_comp]
  exact ⟨J,U',D',Z,hJ,⟨H,hK⟩,⟨S',pos',p',pos'.standard_axis R.axis R.exterior⟩,eq.symm ▸ disk,
    fun d => pos'.capped d R.axis.recognition.shapes.capFace,inside,⟨k,hk,bk,fits⟩,
    disk_spectra P hJ hm hp S' (a.comp k) h' (ba.comp bk) inside⟩

end Relative

open Relative

/-- Corollary 4.5 with the same chosen companion and the same chosen
double chart throughout. All members are obtained by the relative
satellite construction with the specified words. -/
theorem corollary_4_5_marked {m : ℕ} {M : Four} {K : Tubed M} {Δ : Fin m → Region}
    (P : SpectrumInputs) (R : Relative.Inputs) (signs : DiskSigns)
    (h : Hypothesis11 K) (hm : 2 ≤ m) (c : StandardChart Δ) :
    ∃ (J : ℕ → Tubed M) (U D : ℕ → LinkData (Fin m)) (Z : ℕ → Four),
      (∀ n, Realization K c (axisFamily m n) (J n) (U n) (D n) (Z n)) ∧
      SphereFamily D U ∧ DiskFamily Δ (fun n => c.cut (D n)) Z := by
  choose J U D Z f using fun n => realize_member P R signs h c hm (axisFamily_pos _ n)
  choose S s using fun n => (f n).satellite
  have sf := sphere_family P hm (K := J) (fun n => (f n).companion) S
  refine ⟨J,U,D,Z,f,sf,fun n => (f n).disk,?_,c.double R.axis.disk,D,U,
    fun n => (f n).cap R.axis.disk,sf,fun n => (f n).spectra⟩
  intro i j hij
  refine (f i).spectra.distinct (f j).spectra P.links.recognition.product
    (axisFamily_pos _ _) (axisFamily_pos _ _) ?_ (f i).disk (f j).disk
  rintro ⟨σ,e⟩
  exact hij (axisFamily_eq_of_perm hm σ e)

end Brunnian

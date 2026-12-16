module

public import Brunnian.Satellite.Topology
public import Brunnian.Satellite.Criterion

/-!
# Exotic Brunnian sphere links

Theorem A is conditional on a specified companion. The additional
existence input is used only in the final existence consequence.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

structure TheoremAInputs : Prop where
  essential : EssentialInputs
  recognition : RecognitionInputs
  satellite : SatelliteInputs
  avoidance : AvoidanceInputs

variable {ι : Type} [Finite ι] {M : Four} {K : Tubed M}
    {w : FreeGroup ι} {U D : LinkData ι}

structure ExoticModels (D U : LinkData ι) : Prop where
  exterior : Homeomorphic D.X.pts U.X.pts
  complement : Homeomorphic D.O.pts U.O.pts
  surgery : Homeomorphic D.Y.pts U.Y.pts
  different : Different D U

/-- Theorem A's conclusions, including a free basis of actual meridians
of the literal open complement. -/
structure TheoremAConclusion (D U : LinkData ι) : Prop where
  exotic : ExoticBrunnian D.L U.L
  meridians : ∃ b : FreeGroup ι ≃* D.O.π, MeridianBasis D.O D.u b
  models : ExoticModels D U
  compactBasis : D.HasBasis
  excluded : Excluded D

theorem Satellite.exotic_models (S : Satellite K w U D) (P : TheoremAInputs)
    (h : Hypothesis11 K) (ne : w ≠ 1) : ExoticModels D U ∧ Excluded D ∧ D.HasBasis := by
  have t := S.topology P.satellite h.2.1
  have x := S.exclude P.satellite.axis P.essential h ne
  obtain ⟨b,hb,_⟩ := t.group
  exact ⟨⟨t.exterior,t.complement,t.surgery,x.different P.recognition S.unlink⟩,x,b,hb⟩

/-- Theorem A. The arbitrary identification and axis are part of S.
No orientation or component-order condition is imposed in the negative
conclusion about diffeomorphisms of pairs. -/
theorem theorem_A (P : TheoremAInputs) (S : Satellite K w U D) (h : Hypothesis11 K)
    (hm : 2 ≤ Nat.card ι) (hw : BrunnianWord w) : TheoremAConclusion D U := by
  obtain ⟨m,x,b⟩ := S.exotic_models P h hw.1
  have t := S.topology P.satellite h.2.1
  exact ⟨⟨hm,D.system P.recognition.basis.belt_model,S.unlink,t.isotopy,
      fun _ ha => S.proper_unlink P.recognition P.avoidance (hw.deleted ha),m.different.pair⟩,
    D.open_basis P.recognition.link P.recognition.shapes.capFace b,m,b,x⟩

/-- Theorem A in the order of choices of the introduction. The basis and
axis are in the *open* complement. The sphere neighborhoods are chosen later,
and the actual image under the given identification is retained. -/
theorem theorem_A_open_axis (P : TheoremAInputs) (h : Hypothesis11 K)
    (hm : 2 ≤ Nat.card ι) (hw : BrunnianWord w) (un : Spanned U.L (sphere 4))
    (b : FreeGroup ι ≃* U.O.π) (hb : MeridianBasis U.O U.u b)
    {t f : V → V} (ht : IsEmb t handle (int4 U.O.pts)) (hr : Represents U.O t (b w))
    (hf : IsDiff f (sphere 4 \ t '' int4 handle) (K.tube '' cap)) :
    ∃ (V D : LinkData ι), V.L = U.L ∧ (∀ i, D.L i = f '' U.L i) ∧
      TheoremAConclusion D V := by
  let A := P.satellite.axis
  obtain ⟨V,a,ev,ha,ct,cw⟩ := U.tighten A.toRebaseInputs b hb ht hr
  obtain ⟨D,S,_,_,ef⟩ := satellite_from A.link A.shapes.capFace h.1
    (show Spanned V.L (sphere 4) by rw [ev]; exact un) a ha ct cw hf
  exact ⟨V,D,ev,fun i => by rw [← ev,← ef,S.component],theorem_A P S h hm hw⟩

/-- Existence for each admissible word, retaining the positive sign. -/
theorem satellite_of_word (P : TheoremAInputs) (signs : DiskSigns)
    (h : Hypothesis11 K) (w : FreeGroup ι) :
    ∃ (U D : LinkData ι) (S : Satellite K w U D), S.Positive := by
  let _ := Fintype.ofFinite ι
  let R := P.recognition
  obtain ⟨U,un,_,b,hb⟩ := standard_link R.basis R.morse R.link R.std ι
  obtain ⟨D,S,_,p⟩ := positive_satellite P.satellite.axis signs P.essential.lift.dimension
    P.essential.lift.circles K h.1 un b hb w
  exact ⟨U,D,S,p⟩

theorem TheoremAConclusion.no_sphere_summand (h : TheoremAConclusion D U)
    (P : RecognitionInputs) {N : Four} (hn : HomotopyFourSphere N) (s : ℕ) :
    ¬ WithHandles s N.pts D.Y.pts :=
  h.excluded.no_sphere_summand P h.compactBasis hn s

/-- The designated external existence input, in the degree-one form only. -/
theorem exotic_links_exist (P : TheoremAInputs) (signs : DiskSigns)
    (existsK : CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ D U : LinkData (Fin m), TheoremAConclusion D U := by
  obtain ⟨M,K,h⟩ := existsK
  let p : Fin m → ℕ := fun _ => 1
  obtain ⟨U,D,S,_⟩ := satellite_of_word P signs h (axisWord p)
  exact ⟨D,U,theorem_A P S h (by simpa using hm) (BrunnianWord.axis hm (fun _ => Nat.one_pos))⟩

end Brunnian

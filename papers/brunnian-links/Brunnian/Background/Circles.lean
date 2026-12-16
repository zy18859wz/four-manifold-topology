module

public import Brunnian.Background.Reversal
public import Brunnian.Background.Tubes

/-!
# Representatives of arbitrary elements and simultaneous motion of tubes

The sole normal-bundle existence input is the tubular neighborhood theorem
for circles in orientable manifolds. The general position and basing
arguments that produce the cores are separate from this input.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CircleMap

/-- Existence of product tubular neighborhoods, with core coordinates fixed.
The normal bundle over each circle is orientable, hence trivial. -/
def CircleNeighborhoods : Prop :=
  ∀ (X : Four), Orientable X.pts → ∀ {ι : Type} [Finite ι] {f : ι → V → V},
    Curve.System (sphere 1) (int4 X.pts) f →
    ∃ u : ι → V → V, Tubes handle X.pts u ∧ ∀ i, EqOn (u i) (f i) (sphere 1)

theorem embedded_circles (p : Curve.RelativeTransversality) (X : Four)
    {ι : Type} [Finite ι] (x : ι → X.π) :
    ∃ f : ι → V → V, Curve.System (sphere 1) (int4 X.pts) f ∧
      ∀ i, Based X (f i) (x i) := by
  choose u hu using fun i => based_exists X (x i)
  have hc : model.Closed := by
    obtain ⟨S,hs,hs'⟩ := sphere_body (n := 1) (by decide) (by decide)
    change IsCompact (sphere 1) ∧ edge 1 (sphere 1) = ∅
    rw [← hs]
    exact hs'
  obtain ⟨F,hF,he,_⟩ := p model X hc (fun i => (hu i).refl)
  exact ⟨Curve.atTime F (1/2),hF.embeddings le_rfl hc.1 (by constructor <;> norm_num),
    fun i => (hu i).transfer (he i)⟩

theorem standard_realize (p : Curve.RelativeTransversality) (c : CircleNeighborhoods) :
    RealizeCircles := by
  intro X o ι _ x
  obtain ⟨f,hf,he⟩ := embedded_circles p X x
  obtain ⟨u,t,e⟩ := c X o hf
  refine ⟨u,t,fun i => ?_⟩
  obtain ⟨q,hq,h⟩ := he i
  have b : Based X (u i) (x i) := ⟨q,hq.congr (e i).symm,h⟩
  exact b.represents ((t.emb i).restrict Basis.core_subset
    (fun _ hx => t.maps i (Basis.core_subset hx)))

variable {ι : Type} {X : Four} {f u v : ι → V → V} {x : ι → X.π}

theorem Tubes.orient (hu : Tubes handle X.pts u) (h : ∀ i, Represents X (u i) (x i)) :
    ∃ f : ι → V → V, Curve.System (sphere 1) (int4 X.pts) f ∧
      (∀ i, Based X (f i) (x i)) ∧ ∀ i, f i '' sphere 1 = u i '' sphere 1 := by
  choose r d b using fun i => (h i).orient
  have a := hu.restrict Basis.core_subset
  have e (i) : (u i ∘ r i) '' sphere 1 = u i '' sphere 1 := by
    rw [image_comp,(d i).image]
  refine ⟨_,⟨fun i => (a.emb i).comp (d i).toIsEmb,?_⟩,b,e⟩
  intro i j hij
  rw [e i,e j]
  exact a.disjoint hij

theorem move_representatives [Finite ι] (P : Curve.RelativeTransversality)
    (E : Curve.IsotopyExtension) (T : TubularUniqueness handle (sphere 1))
    (hu : Tubes handle X.pts u) (hv : Tubes handle X.pts v)
    (h : ∀ i, Represents X (u i) (x i)) (g : ∀ i, Represents X (v i) (x i)) :
    ∃ B : Region, IsCompact B ∧ B ⊆ int4 X.pts ∧ ∃ H : Motion true X.pts (X.pts \ B),
      ∀ i, H.last '' (u i '' handle) = v i '' handle ∧
        H.last '' (u i '' sphere 1) = v i '' sphere 1 := by
  obtain ⟨p,a,b,e⟩ := hu.orient h
  obtain ⟨q,c,d,k⟩ := hv.orient g
  obtain ⟨C,hc,cs,H,m⟩ := circle_isotopy P E a c (fun i => (b i).homotopic (d i))
  have he (i) : (H.last ∘ u i) '' sphere 1 = v i '' sphere 1 := by
    rw [image_comp,← e i,← image_comp,image_congr (m i),k i]
  obtain ⟨B,cb,bs,K,gk⟩ := T.match_tubes Basis.core_subset hu hv hc cs H
    (fun _ _ _ => rfl) he
  refine ⟨B,cb,bs,K,fun i => ⟨(gk i).2,?_⟩⟩
  rw [← image_comp,image_congr (gk i).1,he]

theorem standard_motion (P : Curve.RelativeTransversality) (E : Curve.IsotopyExtension)
    (T : TubularUniqueness handle (sphere 1)) : CompactTubeMotion := by
  intro ι _ X u v x hu hv h g
  obtain ⟨C,hc,cs,H,e⟩ := move_representatives P E T hu hv h g
  exact ⟨H.last,C,H.diff sdiff_subset,hc,cs,H.last_fixed,e⟩

end Brunnian

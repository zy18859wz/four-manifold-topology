import EmbeddedSurfaces.Algebra.RimRetraction
import EmbeddedSurfaces.Algebra.AlexanderDiagram
import Mathlib.GroupTheory.NoncommCoprod

/-! # The two Alexander-module diagrams for surgery

In the disk surgery the edge is the common meridian. In rim surgery
the edge is the direct product of this meridian circle and the push-off
circle. Both group pushouts admit projections to *both* factors. The
knot-side projection kills the old curve because its character is zero.
-/

namespace EmbeddedSurfaces.Amalgam
variable {A B : Type u} {C D : Type*} [Group A] [Group B] [Group C] [Group D]
variable (l : C →* A) (j : C →* B) (f : A →* D) (g : B →* D)

private def onVertex : (i : Bool) → Vertex A B i →* D
  | false => f
  | true => g

def lift (h : f.comp l = g.comp j) : GroupPushout l j →* D :=
  Monoid.PushoutI.lift (onVertex f g) (f.comp l) (by
    intro i
    cases i with
    | false => rfl
    | true => exact h.symm)

@[simp] theorem lift_left (h : f.comp l = g.comp j) (a : A) :
    lift l j f g h (left l j a) = f a := by simp [lift, left, onVertex]

@[simp] theorem lift_right (h : f.comp l = g.comp j) (b : B) :
    lift l j f g h (right l j b) = g b := by simp [lift, right, onVertex]

theorem generated_by_vertices (N : Subgroup (GroupPushout l j))
    (hA : (left l j).range ≤ N) (hB : (right l j).range ≤ N) : N = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using Monoid.PushoutI.induction_on with
  | of i g =>
    cases i with
    | false => exact hA ⟨g,rfl⟩
    | true => exact hB ⟨g,rfl⟩
  | base c =>
    rw [← Monoid.PushoutI.of_apply_eq_base (edge l j) false]
    exact hA ⟨l c,rfl⟩
  | mul _ _ h₁ h₂ => exact N.mul_mem h₁ h₂

end EmbeddedSurfaces.Amalgam

namespace EmbeddedSurfaces.Alexander
open Amalgam
universe u
variable {G K : Type u} [Group G] [Group K] (a : Marking G) (b : Marking K)

private abbrev Zc := Multiplicative ℤ

/-- The inclusion of integer powers of the positive meridian. -/
def powers (a : Marking G) : Zc →* G := zpowersHom G a.meridian

@[simp] theorem powers_apply (a : Marking G) (n : Zc) :
    powers a n = a.meridian ^ n.toAdd := rfl

@[simp] theorem character_powers (a : Marking G) (z : Zc) : a.character (powers a z) = z := by
  rw [powers_apply, map_zpow, a.positive]
  exact (MonoidHom.apply_mint Zc (MonoidHom.id Zc) z).symm

section Assembly

variable {P : Type*} [Group P] (i : G →* P) (p : P →* G)
    (hpi : ∀ g, p (i g) = g)

private def markedPushout : Marking P where
  character := a.character.comp p
  meridian := i a.meridian
  positive := (congrArg a.character (hpi a.meridian)).trans a.positive

private def assemble (j : K →* P) (q : P →* K)
    (hμ : j b.meridian = i a.meridian) (hqj : ∀ k, q (j k) = k)
    (hpj : ∀ k, p (j k) = powers a (b.character k))
    (hqi : ∀ g, q (i g) = powers b (a.character g))
    (hgen : i.range ⊔ j.range = ⊤) : Diagram a b (markedPushout a i p hpi) where
  i := i
  j := j
  p := p
  q := q
  i_meridian := rfl
  j_meridian := hμ
  p_character := fun _ => rfl
  pi_id := hpi
  qj_id := hqj
  pj_cyclic := hpj
  qi_cyclic := hqi
  generate := hgen
  q_character x := by
    let L := (b.character.comp q).eqLocus (a.character.comp p)
    have hin : i.range ⊔ j.range ≤ L := by
      apply sup_le
      · rintro _ ⟨g,rfl⟩
        change b.character (q (i g)) = a.character (p (i g))
        rw [hqi, hpi, character_powers]
      · rintro _ ⟨k,rfl⟩
        change b.character (q (j k)) = a.character (p (j k))
        rw [hpj, hqj, character_powers]
    rw [hgen] at hin
    exact hin (Subgroup.mem_top x)

end Assembly

namespace Disk

abbrev Pushout := GroupPushout (powers a) (powers b)

def toOld : Pushout a b →* G :=
  retract (powers a) (powers b) b.character (character_powers b)

def marking : Marking (Pushout a b) :=
  markedPushout a (left (powers a) (powers b)) (toOld a b)
    (retract_left _ _ _ _)

def diagram : Diagram a b (marking a b) := by
  let f := (powers b).comp a.character
  have h : f.comp (powers a) = (MonoidHom.id K).comp (powers b) := by
    exact MonoidHom.ext fun z => congrArg (powers b) (character_powers a z)
  let q := lift (powers a) (powers b) f (MonoidHom.id K) h
  refine assemble a b _ _ _ (right (powers a) (powers b)) q ?_ ?_ ?_ ?_ ?_
  · simpa using (edge_identification (powers a) (powers b) (Multiplicative.ofAdd 1)).symm
  · exact lift_right _ _ _ _ h
  · exact retract_right _ _ _ _
  · exact lift_left _ _ _ _ h
  · exact generated_by_vertices _ _ _ le_sup_left le_sup_right

end Disk

namespace Rim

variable (h : G) (hc : Commute a.meridian h) (hz : a.character h = 1)

/-- Incidence map with ordered basis meridian, push-off. -/
def oldEdge : Zc × Zc →* G :=
  (powers a).noncommCoprod (zpowersHom G h)
    (fun x y => (hc.zpow_left x.toAdd).zpow_right y.toAdd)

/-- Abelianize the meridian coordinate on the new vertex while holding the
external circle coordinate fixed. -/
def projEdge : K × Zc →* Zc × Zc := b.character.prodMap (MonoidHom.id Zc)

theorem proj_split : Function.LeftInverse (projEdge b) (RimSurgery.knotEdge b.meridian) :=
  fun z => Prod.ext (character_powers b z.1) rfl

include hz in
theorem character_oldEdge (z : Zc × Zc) : a.character (oldEdge a h hc z) = z.1 := by
  change a.character (powers a z.1 * h ^ z.2.toAdd) = z.1
  rw [map_mul, character_powers, map_zpow, hz, one_zpow, mul_one]

abbrev Pushout := GroupPushout (oldEdge a h hc) (RimSurgery.knotEdge b.meridian)

def toOld : Pushout a b h hc →* G :=
  retract (oldEdge a h hc) (RimSurgery.knotEdge b.meridian) (projEdge b) (proj_split b)

def marking : Marking (Pushout a b h hc) :=
  markedPushout a (left (oldEdge a h hc) _) (toOld a b h hc) (retract_left _ _ _ _)

include hz in
def diagram : Diagram a b (marking a b h hc) := by
  let l := oldEdge a h hc
  let k := RimSurgery.knotEdge b.meridian
  let i := left l k
  let j := (right l k).comp (MonoidHom.inl K Zc)
  let f := (powers b).comp a.character
  have he : f.comp l = (MonoidHom.fst K Zc).comp k :=
    MonoidHom.ext fun z => congrArg (powers b) (character_oldEdge a h hc hz z)
  let q := lift l k f (MonoidHom.fst K Zc) he
  refine assemble a b i (toOld a b h hc) _ j q ?_ ?_ ?_ ?_ ?_
  · have heq := (edge_identification l k (Multiplicative.ofAdd 1, 1)).symm
    change right l k (b.meridian, 1) = left l k a.meridian
    change right l k (b.meridian ^ (1 : ℤ), 1) =
      left l k (a.meridian ^ (1 : ℤ) * h ^ (0 : ℤ)) at heq
    simpa using heq
  · intro x
    exact lift_right _ _ _ _ he (x,1)
  · intro x
    have heq := retract_right l k (projEdge b) (proj_split b) (x,1)
    change toOld a b h hc (right l k (x, 1)) = a.meridian ^ (b.character x).toAdd
    change toOld a b h hc (right l k (x, 1)) = a.meridian ^ (b.character x).toAdd * h ^ (0 : ℤ) at heq
    simpa using heq
  · exact lift_left _ _ _ _ he
  · apply generated_by_vertices l k _ le_sup_left
    rintro _ ⟨⟨x,z⟩, rfl⟩
    have hsplit : (x,z) = (x, (1 : Zc)) * ((1 : K), z) := by simp
    rw [hsplit, map_mul]
    apply Subgroup.mul_mem _
    · exact (le_sup_right : j.range ≤ i.range ⊔ j.range) ⟨x,rfl⟩
    apply (le_sup_left : i.range ≤ i.range ⊔ j.range)
    use l (1,z)
    simpa [i,k,RimSurgery.knotEdge] using edge_identification l k (1,z)

end Rim
end EmbeddedSurfaces.Alexander

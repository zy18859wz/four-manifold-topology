import EmbeddedSurfaces.Geometry.SeedEvenRibbonFamily
import EmbeddedSurfaces.Geometry.SeedEvenRibbonPage

/-! The translated circuits form an embedded annulus in the actual smooth
surface. Two points which agree on displaced circuits have the same
transverse coordinate and agree on the central signed circuit. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace EmbeddedSurfaces.Geometry.Seed.EvenRibbon
open ProductMarking HeightBall FirstChords PolygonTransport EvenFirstCircuit PageBoundary
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable {g : ℕ}
private theorem translates (i : Fin g) {b c : Bool} {t s u v : unitInterval}
    (eqn : quotient g (line i b t s)=quotient g (line i c u v)) :
    s=v ∧ ∀ k : unitInterval,quotient g (line i b t k)=quotient g (line i c u k) := by
  obtain ⟨rfl,rfl⟩:=coordinate i eqn
  refine ⟨rfl,fun k => ?_⟩
  by_cases bc:b=c
  · subst c; rfl
  have one : t=1 := by
    rcases lifts i eqn with e|hh
    · have x:=congrArg (fun q : Square => q.val.1) e
      cases b <;> cases c
      · exact (bc rfl).elim
      · exact ((line_separated i t s s).ne x).elim
      · exact ((line_separated i t s s).ne x.symm).elim
      · exact (bc rfl).elim
    · exact hh.1
  subst t; rw [line_one,line_one]
  cases b <;> cases c
  · rfl
  · exact identified i false _
  · exact (identified i false _).symm
  · rfl

def pc {g : ℕ} : C(surface g,Page g×unitInterval) :=
  (ContinuousMap.subtypeVal _).comp (surfaceEquiv g : C(surface g,wall g))
theorem pc_injective : Injective (@pc g) := Subtype.val_injective.comp (surfaceEquiv g).injective
def plate (h : Bool) : unitInterval := if h then 1 else 0
theorem pc_bank (i j : Fin g) (h b : Bool) (t s : unitInterval) :
    pc (bank i j h b t s)=(quotient g (line (disk i j h) b t s),plate h) := by
  cases h <;> exact (actual g).apply_symm_apply _
theorem pc_side (b : Bool) (t s : unitInterval) :
    pc (side (g:=g) b t s)=(southMap g (endpoint g b s),unitInterval.symm t) := (actual g).apply_symm_apply _

inductive Tile
  | panel (h b : Bool) (t : unitInterval)
  | rim (b : Bool) (t : unitInterval)
def Tile.path (i j : Fin g) : Tile → C(unitInterval,surface g)
  | .panel h b t => bank i j h b t
  | .rim b t => side b t

theorem tiles (i j : Fin g) (f : C(unitInterval,surface g)) : f∈range (family i j) ↔ ∃ c : Tile, c.path i j=f := by
  rw [family_range]
  simp only [mem_union,mem_iUnion,mem_range]
  exact ⟨fun h => h.elim (fun ⟨b,c,t,e⟩ => ⟨.panel b c t,e⟩) (fun ⟨b,t,e⟩ => ⟨.rim b t,e⟩),
    fun h => by rcases h with ⟨c,e⟩; cases c with
                | panel h b t => exact Or.inl ⟨h,b,t,e⟩
                | rim b t => exact Or.inr ⟨b,t,e⟩⟩

private theorem bank_side (i j : Fin g) (h b c : Bool) (t u s v : unitInterval)
    (e : bank i j h b t s=side c u v) : s=v ∧ bank i j h b t half=side c u half := by
  have k:=congrArg pc e
  rw [pc_bank,pc_side] at k
  have he : quotient g (line (disk i j h) b t s)=quotient g (line (disk i j h) c 0 v) :=
    (congrArg Prod.fst k).trans ((congrArg (quotient g) (line_zero (disk i j h) c v)).symm)
  obtain ⟨x,y⟩:=translates _ he
  refine ⟨x,pc_injective ?_⟩
  rw [pc_bank,pc_side]
  have ht:=congrArg (fun p : Page g × unitInterval => p.2) k
  exact Prod.ext ((y _).trans (congrArg (quotient g) (line_zero ..))) ht

private theorem no_collisions (i j : Fin g) (a f : Tile) (s v : unitInterval)
    (he : a.path i j s=f.path i j v) : s=v ∧ a.path i j half=f.path i j half := by
  cases a with
  | panel h c t =>
    cases f with
    | panel k e u =>
      have hh:=congrArg pc he
      change pc (bank i j h c t s)=pc (bank i j k e u v) at hh
      rw [pc_bank,pc_bank] at hh
      have eqn : h=k := by
        have z:=congrArg (fun p : Page g × unitInterval => p.2) hh
        cases h <;> cases k <;> simp_all [plate]
      subst k
      obtain ⟨same,trans⟩:=translates (disk i j h) (congrArg Prod.fst hh)
      refine ⟨same,pc_injective ?_⟩
      change pc (bank i j h c t half)=pc (bank i j h e u half)
      rw [pc_bank,pc_bank]; exact Prod.ext (trans _) rfl
    | rim b u => exact bank_side i j h c b t u s v he
  | rim b t =>
    cases f with
    | panel h c u =>
      have k:=bank_side i j h c b u t v s he.symm
      exact ⟨k.1.symm,k.2.symm⟩
    | rim c u =>
      have hh:=congrArg pc he
      change pc (side b t s)=pc (side c u v) at hh
      rw [pc_side,pc_side] at hh
      have eq : quotient g (line i b 0 s)=quotient g (line i c 0 v) := by
        rw [line_zero,line_zero]; exact congrArg Prod.fst hh
      obtain ⟨same,trans⟩:=translates i eq
      refine ⟨same,pc_injective ?_⟩
      change pc (side b t half)=pc (side c u half)
      rw [pc_side,pc_side]
      have z:=trans half; rw [line_zero,line_zero] at z
      have ht:=congrArg (fun p : Page g × unitInterval => p.2) hh
      exact Prod.ext z ht

theorem embedding (i j : Fin g) : IsEmbedding (annulus i j) := by
  apply IsClosedEmbedding.isEmbedding
  apply (annulus i j).continuous.isClosedEmbedding
  rintro ⟨z,s⟩ ⟨v,t⟩ e
  obtain ⟨c,hc⟩:=(tiles i j _).mp (mem_range_self z)
  obtain ⟨d,hd⟩:=(tiles i j _).mp (mem_range_self v)
  have eqn : c.path i j s=d.path i j t := by rw [hc,hd]; exact e
  obtain ⟨equal,mid⟩:=no_collisions i j c d s t eqn
  have h : annulus i j (z,half)=annulus i j (v,half) := by rw [hc,hd] at mid; exact mid
  rw [center_at,center_at] at h
  have ord : center false<center true := by change (1/4:ℝ)<1/2; norm_num
  exact Prod.ext (((EvenSimpleCircuit.simple ord i j).comp RimIncidence.angleEquiv.symm.isEmbedding).injective h) equal
end EmbeddedSurfaces.Geometry.Seed.EvenRibbon
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.embedding

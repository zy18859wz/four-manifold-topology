import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import EmbeddedSurfaces.Geometry.SeedEvenSurfaceGroup
import EmbeddedSurfaces.Geometry.SeedSeamLongitudes
import EmbeddedSurfaces.Geometry.SeedPagePeripheral

/-! Integral coordinate on the geometric even peripheral subgroup. Its
positive generator is the increasing turn in the actual south boundary. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen commutatorElement
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking BoundaryCircles RimIncidence HorizontalBank PolygonTransport
variable (r : ℕ) (hr : 0<r)
local notation "g" => 2*r
local notation "D" => evenRegions r hr
local notation "P" => cover D
local notation "w" => SeamLongitudes.main g (by omega)
local notation "j" => (peripheral D ())
private abbrev perm := Equiv.Perm (Fin 3)
private def letters (i : Fin (2*r)) : perm := if i.val=0 then Equiv.swap 0 1 else
  if i.val=1 then Equiv.swap 1 2 else 1

private theorem detects (n : ℕ) (h : 2*n≤g) :
    SeamLongitudes.handles (letters r) n h =
      if n=0 then 1 else ⁅(Equiv.swap 0 1 : perm),(Equiv.swap 1 2 : perm)⁻¹⁆ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [SeamLongitudes.handles,letters]
    | succ n =>
      change SeamLongitudes.handles _ (n+1) _ * ⁅_,_⁻¹⁆ = _
      rw [ih]
      simp [letters,show ¬2*(n+1)=0 by omega, show ¬2*(n+1)=1 by omega,
        show ¬2*(n+1)+1=0 by omega,show ¬2*(n+1)+1=1 by omega]

private theorem main_ne : w≠1 := by
  let B := (castGroup (rootSouth g)).symm.trans (BankBasis.equivalence g).symm
  let F := (FreeGroup.lift (letters r)).comp B.toMonoidHom
  have ev : ∀ i, F (castGroup (rootSouth g) (generator i))=letters r i := by
    intro i
    change FreeGroup.lift _ ((BankBasis.equivalence g).symm ((castGroup _).symm ((castGroup _) _)))=_
    rw [MulEquiv.symm_apply_apply,←BankBasis.equivalence_of g i,MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]
  have m := SeamLongitudes.even_eval r hr F (letters r) ev
  rw [detects,if_neg hr.ne'] at m
  intro h
  rw [h,map_one] at m
  exact (show (1:perm)≠⁅(Equiv.swap 0 1 : perm),(Equiv.swap 1 2 : perm)⁻¹⁆ by
    intro h
    have e := congrArg (fun z : perm => z 0) h
    exact (by decide : (1:perm) 0 ≠ ⁅(Equiv.swap 0 1 : perm),(Equiv.swap 1 2 : perm)⁻¹⁆ (0 : Fin 3)) e) m

theorem even_main_infinite : ¬IsOfFinOrder w := by
  intro hw
  obtain ⟨n,hn,h⟩ := hw.exists_pow_eq_one
  let B := (castGroup (rootSouth g)).symm.trans (BankBasis.equivalence g).symm
  have e : B w ^ n= (1 : FreeGroup (Fin g)) ^n := by rw [←map_pow,h,map_one,one_pow]
  exact main_ne r hr (B.injective (((Commute.one_right _).eq_of_pow_eq_pow hn.ne' e).trans B.map_one.symm))

private def annulusEven : (P).E () () ≃ₜ Clock × Middle := by
  letI : Unique (CircuitIndex.Color g) := {
    default := 0
    uniq := fun x => Fin.ext (by have hx:=x.isLt; change x.val<1+(2*r)%2 at hx
                                 change x.val=0; omega) }
  let first := (Homeomorph.setCongr (inter_univ (perimeter g))).trans
    ((equivalence g (by omega)).trans (Homeomorph.uniqueProd _ _))
  exact (seamEquiv g univ).trans (first.prodCongr (Homeomorph.refl _))

local notation "x₀" => (P).overlapBasepoint () ()
local notation "A" => annulusEven r hr
private theorem turned (t : unitInterval) :
    ((A).symm ((t.val:Clock),((A) x₀).2)).val.val.1=(MainBoundaryTurn.onceAround g (by omega) t).val := by
  rw [MainBoundaryTurn.angle]
  rfl

private theorem source_clock : ((A) x₀).1=0 := by
  have sou : (x₀).val.val.1=south g := even_preferred_point r hr
  have t := turned r hr 0
  rw [Path.source,PageCircuit.south_eq] at t
  let a := (A).symm (0,((A) x₀).2)
  have p : a=x₀ := by
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (show a.val.val.1=(x₀).val.val.1 by simpa [a,sou] using t) rfl
  exact congrArg Prod.fst ((congrArg (A) p).symm.trans ((A).apply_symm_apply _))

private def lifted : Path x₀ x₀ where
  toFun t := (A).symm ((t.val:Clock),((A) x₀).2)
  continuous_toFun := by apply (A).symm.continuous.comp; fun_prop
  source' := (A).symm_apply_eq.mpr (Prod.ext (by simpa using (source_clock r hr).symm) rfl)
  target' := (A).symm_apply_eq.mpr (Prod.ext ((AddCircle.coe_period (1:ℝ)).trans (source_clock r hr).symm) rfl)

private instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
private instance : ContractibleSpace Middle := (convex_Ioo ..).contractibleSpace
  ⟨1/2,by constructor <;> norm_num⟩

private def evenEdgeCoordinate : (P).OverlapGroup () () ≃* Zc := by
  let q := (A) x₀
  let F := loopEquiv (A).toHomotopyEquiv x₀
  let proj : Loops Clock q.1 × Loops Middle q.2 ≃* Loops Clock q.1 :=
    MulEquiv.ofBijective (MonoidHom.fst ..) ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _),
      fun y => ⟨(y,1),rfl⟩⟩
  exact ((F.trans (product q.1 q.2)).trans proj).trans
     ((AddCircle.windingNumberIso _).op.trans MulOpposite.opMulEquiv.symm)

private theorem winds : evenEdgeCoordinate r hr (toLoop (.mk (lifted r hr)))=.ofAdd 1 := by
  let γ := ((lifted r hr).map (A).continuous).map continuous_fst
  let f : C(unitInterval, ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have H : (fun t:ℝ => (t:Clock)) ∘ f=γ := funext (fun t =>
    (congrArg Prod.fst ((A).apply_symm_apply ((t.val:Clock),((A) x₀).2))).symm)
  change AddCircle.windingNumber (.of (.mk γ))=1
  exact_mod_cast (show (AddCircle.windingNumber (.of (.mk γ)):ℝ)=1 by
    simpa [f] using AddCircle.windingNumber_eq_div γ f H)

private theorem cast_heq {X : Type} [TopologicalSpace X] {p q : X} (e : p=q) (u : Loops X p) :
    HEq (toPathClass (castGroup e u)) (toPathClass u) := by subst q; rfl

private theorem access_constant (t : unitInterval) : rootPath D () t=south g := by
  unfold rootPath; rw [dif_pos (even_preferred_point r hr).symm]; rfl

private theorem collapse_access {X : Type} [TopologicalSpace X] {p q : X} (a : Path p q)
    (h : ∀ t, a t=p) (z : Arrow q q) (v : Arrow p p) (ev : HEq z v) :
    (.mk a : Arrow p q) ▷ z ▷ (Path.Homotopic.Quotient.mk a).symm=v := by
  obtain rfl : q=p := by simpa using h 1
  have ea : a=Path.refl q := Path.ext (funext h)
  rw [ea]
  change (.refl q : Arrow q q) ▷ z ▷ (.refl q : Arrow q q)=v
  simpa using eq_of_heq ev

theorem even_turn : j (toLoop (.mk (lifted r hr)))=w := by
  apply toPathClass_injective
  rw [peripheral,toPathClass_mapBasedLoops,toPathClass_toLoop]
  apply (collapse_access (rootPath D ()) (access_constant r hr) _ _)
  apply HEq.trans _ (cast_heq (rootSouth g) _).symm
  apply Path.Homotopic.hpath_hext
  exact turned r hr

theorem even_peripheral_range : (j).range=Subgroup.zpowers w := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    let k := ((evenEdgeCoordinate r hr) y).toAdd
    refine ⟨k,?_⟩
    change w ^ k=j y
    rw [←even_turn r hr,←map_zpow]
    apply congrArg
    apply (evenEdgeCoordinate r hr).injective
    rw [map_zpow,winds]
    exact (MonoidHom.apply_mint _ (MonoidHom.id _) ((evenEdgeCoordinate r hr) y)).symm
  · exact Subgroup.zpowers_le.mpr ⟨_,even_turn r hr⟩

/-- The integral parameter follows the actual increasing south turn. -/
def evenBoundaryIso : Zc ≃* (j).range := by
  let f := zpowersHom _ w
  have e : f.range=(j).range := by rw [even_peripheral_range]; rfl
  have inj : Injective f := fun _ _ h => Multiplicative.toAdd.injective
    ((injective_zpow_iff_not_isOfFinOrder.mpr (even_main_infinite r hr)) h)
  exact (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr e)

theorem even_generator : (evenBoundaryIso r hr (.ofAdd 1)).val=w := zpow_one _

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.evenBoundaryIso
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.even_generator

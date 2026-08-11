import Crush
import Cedar.Thm

/-!
Case study for using `crush` as an interactive leaf tactic in Cedar foundation
proofs. Every example uses kernel reconstruction rather than `Crush.crushSorry`.
-/

namespace Cedar.CrushCaseStudy

open Cedar.Spec Cedar.Slice Cedar.Data Cedar.TPE Cedar.Validation Cedar.Thm
open Crush

set_option crush.timeout 20
set_option crush.trust "reconstruct"

example :
  IsSoundPolicySlice r es slice₁ ps →
  IsSoundPolicySlice r es slice₂ slice₁ →
  IsSoundPolicySlice r es slice₂ ps
:= by
  simp only [IsSoundPolicySlice, List.subset_def]
  crush

example {schema : Schema} {p : Policy}
  {preq : PartialRequest} {pes : PartialEntities} {r : Residual} :
  evaluatePolicy schema p preq pes = .ok r →
  ∃ env, schema.environment? preq.principal.ty preq.resource.ty preq.action = .some env
:= by
  intro h
  simp only [evaluatePolicy] at h
  split at h <;> crush

example {policy : Policy} {request : Request} {entities : Entities} :
  hasError policy request entities →
  ∃ err, evaluate policy.toExpr request entities = .error err
:= by
  intro h
  unfold hasError at h
  split at h <;> crush

example {α : Type u_1} [BEq α] (xs ys : List α) :
  (xs.removeAll ys).length ≤ xs.length
:= by
  simp only [List.removeAll]
  have h := List.length_filter_le (fun x => !List.elem x ys) xs
  crush

example {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} :
  List.Forall₂ R xs ys →
  ∀ x ∈ xs, ∃ y ∈ ys, R x y
:= by
  intro h
  induction h
  case nil => simp
  case cons =>
    simp only [List.mem_cons] at *
    crush

example {α β ε : Type} {r : Except ε α} {f : α → Except ε β} {e : ε}
  (hr : r ≠ .error e)
  (hf : ∀ a, r = .ok a → f a ≠ .error e) :
  (r >>= f) ≠ .error e
:= by
  crush [Except.bind_ok, Except.bind_err, *]

set_option crush.backend "cvc5" in
example {bv₁ bv₂ : BitVec 64} {i₁ i₂ : Int64}
  (h₀ : Int64.MIN ≤ i₁.toInt + i₂.toInt ∧ i₁.toInt + i₂.toInt ≤ Int64.MAX)
  (h₁ : BitVec.toInt bv₁ = i₁.toInt)
  (h₂ : BitVec.toInt bv₂ = i₂.toInt) :
  BitVec.toInt (bv₁ + bv₂) = i₁.toInt + i₂.toInt
:= by
  generalize hv₁ : i₁.toInt = j₁
  generalize hv₂ : i₂.toInt = j₂
  simp only [hv₁, hv₂, Int64.MIN, Int64.MAX] at h₀
  simp only [BitVec.toInt_eq_toNat_cond, Nat.reducePow, Int.reduceNeg,
    BitVec.toNat_add, Int.natCast_emod, Int.natCast_add] at *
  split <;> crush

end Cedar.CrushCaseStudy

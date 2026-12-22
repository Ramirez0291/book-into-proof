import HongLouMeng.Shuofa

/-!
# 圈点句法

```
第一回　回目

　　叙述。不参与证明。
◎　圈句。须在说法表中，且走得通。
　　『原文引句。』

回终
```

`◇　楔子` 与 `◇　正文` 把一回分作两段：楔子自混沌起，自成一个世界；
正文接上一回的终态，第一回则自混沌起。不分段的，全回都是正文。

每回得到三样东西（以第一回为例）：`第一回.事`、`第一回.终`、`第一回.可行`。
有楔子的，另有 `第一回.楔子`、`第一回.楔子终`、`第一回.楔子可行`。
-/

namespace HongLouMeng
open Lean Parser Elab Command

private def «一行» : ParserFn := rawFn (takeUntilFn (· == '\n'))

private partial def «逐行» : ParserFn := fun c s =>
  let i := s.pos
  if c.atEnd i then s.mkUnexpectedError "此回没有收束，缺「回终」" else
  let s := «一行» c s
  if (String.Pos.Raw.extract c.inputString i s.pos).trimAscii.toString == "回终" then s
  else if c.atEnd s.pos then s.mkUnexpectedError "此回没有收束，缺「回终」"
  else «逐行» c (s.next c s.pos)

def «回文» : Parser := { fn := nodeFn `HongLouMeng.«回文» «逐行» }
@[combinator_formatter «回文»] def «回文».formatter : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer «回文»] def «回文».parenthesizer : PrettyPrinter.Parenthesizer := pure ()

@[command_parser] def «回» := leading_parser "第" >> «回文»

/-- 去掉行首圈号、全角空格与句末标点 -/
def «净句» (s : String) : String :=
  String.ofList (s.toList.filter fun c => !"◎◇。　 \r".toList.contains c)

private unsafe def «取世界之实» (n : Name) : CommandElabM «世界» :=
  liftTermElabM <| Meta.evalExpr «世界» (mkConst ``«世界») (mkConst n)
@[implemented_by «取世界之实»] private opaque «取世界» (n : Name) : CommandElabM «世界»

structure «段» where
  «始» : Name
  «今世» : «世界»
  «事列» : List «事» := []

private def «立段» («回名» «事名» «终名» «可行名» : String) (d : «段») : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let nm (s : String) := ns ++ Name.mkSimple «回名» ++ Name.mkSimple s
  let «定» (s : String) (ty v : Expr) : TermElabM Unit := addAndCompile <| .defnDecl
    { name := nm s, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  liftTermElabM do
    «定» «事名» (toTypeExpr (List «事»)) (toExpr d.«事列»)
    «定» «终名» (toTypeExpr «世界») (toExpr d.«今世»)
  let id (n : Name) := mkIdent (`_root_ ++ n)
  elabCommand (← `(theorem $(id (nm «可行名»)) :
    «推演» $(mkIdent d.«始») $(mkIdent (nm «事名»)) = some $(mkIdent (nm «终名»)) := by decide +kernel))

@[command_elab «回»] def «编回» : CommandElab := fun stx => do
  let «行» := stx[1].getArgs
  let some «首» := «行»[0]? | throwError "缺回目"
  let «号» := String.ofList («首».getAtomVal.toList.takeWhile (· != '回'))
  let some n := «读数» «号».toList | throwErrorAt «首» "回数不识：「{«号»}」"
  unless «写数» n == «号» do throwErrorAt «首» "回数请写作「{«写数» n}」"
  let «正文起» : CommandElabM «段» := do
    if n == 1 then return { «始» := ``«混沌», «今世» := «混沌» }
    let «前» := (← getCurrNamespace) ++ Name.mkSimple s!"第{«写数» (n-1)}回" ++ Name.mkSimple "终"
    unless (← getEnv).contains «前» do throwErrorAt «首» "须先引入第{«写数» (n-1)}回"
    return { «始» := «前», «今世» := ← «取世界» «前» }
  let mut «楔子» : Option «段» := none
  let mut «在楔子» := false
  let mut d ← «正文起»
  let mut «有误» := false
  for l in «行».toList.drop 1 do
    let t := l.getAtomVal.trimAscii.toString
    let «句» := «净句» t
    if «句».isEmpty || t == "回终" then continue
    match t.toList.head? with
    | some '◇' =>
      if «句» == "楔子" && «楔子».isNone && d.«事列».isEmpty then
        «在楔子» := true; d := { «始» := ``«混沌», «今世» := «混沌» }
      else if «句» == "正文" && «在楔子» then
        «楔子» := some d; «在楔子» := false; d ← «正文起»
      else throwErrorAt l "分段只认「◇　楔子」在前、「◇　正文」在后"
    | some '◎' =>
      match «识句» «句» with
      | none =>
        if let some q := «不识之实» «句».toList then logErrorAt l m!"引号里的事不识：「{q}」"
        else logErrorAt l m!"此句不识：「{«句»}」。相近的说法有：{«荐说法» «句»}"
        «有误» := true
      | some e => match «走» d.«今世» e with
        | none => throwErrorAt l m!"此事走不通：「{«句»}」。{«缘故» d.«今世» e}。"
        | some w => d := { d with «今世» := w, «事列» := d.«事列» ++ [e] }
    | _ =>
      for s in t.splitOn "。" do
        if («识句» («净句» s)).isSome then logWarningAt l m!"「{«净句» s}」可以入证，要不要加圈？"
  if «有误» then return
  if «在楔子» then throwErrorAt «首» "有楔子而无正文"
  let «回名» := s!"第{«号»}回"
  if let some x := «楔子» then «立段» «回名» "楔子" "楔子终" "楔子可行" x
  «立段» «回名» "事" "终" "可行" d

/-! ## 查账：不许欠着 -/

/-- 查全书每个定义与定理。只放行 Lean 自带的三条公理，`sorry` 与自设公理一概报错。 -/
elab "查账" : command => do
  let env ← getEnv
  let «准» := [``propext, ``Quot.sound, ``Classical.choice]
  let mut «数» := 0
  for («模块», «内容») in env.header.moduleNames.zip env.header.moduleData do
   unless (`HongLouMeng).isPrefixOf «模块» do continue
   for n in «内容».constNames do
    if n.isInternal then continue
    let «欠» := (← liftCoreM (collectAxioms n)).filter (!«准».contains ·)
    unless «欠».isEmpty do logError m!"{n} 欠着：{«欠».toList}"
    «数» := «数» + 1
  if «数» == 0 then logError "一条也没有查到"

end HongLouMeng

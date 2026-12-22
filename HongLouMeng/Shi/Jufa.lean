import HongLouMeng.Quandian

/-! # 试句法：该认的认得，该拦的拦得住 -/

namespace HongLouMeng.«试»

/-- 说法表里每一种样子，填上人名地名后都认得出 -/
def «填样» (s : String) : String :=
  [("甲", "甄士隐"), ("乙", "贾雨村"), ("丁", "葫芦庙"), ("戊", "仁清巷"), ("数", "五十")].foldl
    (fun s (a, b) => s.replace a b) s
#guard «说法表».all fun f => («识句» («填样» f.«样»)).isSome
#guard «识句» "士隐赠给雨村五十两银子" = some (.«赠银» .«甄士隐» .«贾雨村» 50)
#guard «识句» "甄士隐来到太虚幻境" = none

#guard (List.range 200).all fun n => n = 0 || «读数» («写数» n).toList = some n
#guard «读数» "三万六千五百零一".toList = some 36501
#guard «读数» "五五".toList = none
#guard «读数» "".toList = none

/-- error: 此句不识：「士隐撞见雨村」。相近的说法有：[甲在梦中见到通灵宝玉, 甲在梦中遇见乙] -/
#guard_msgs in
第一回　不识之句
◎　士隐撞见雨村。
回终

/-- error: 此事走不通：「贾雨村进京赶考」。贾雨村身边至少要有1两银子。 -/
#guard_msgs in
第一回　没有盘缠
◎　贾雨村寄居在葫芦庙。
◎　贾雨村进京赶考。
回终

/-- error: 此事走不通：「英莲来到甄家」。不可英莲已走失。 -/
#guard_msgs in
第一回　走失的人不能自己走回来
◎　甄士隐住在甄家。
◎　霍启住在甄家。
◎　甄士隐有个女儿叫英莲。
◎　霍启丢了英莲。
◎　英莲来到甄家。
回终

/-- warning: 「甄士隐住在仁清巷」可以入证，要不要加圈？ -/
#guard_msgs in
第一回　漏圈
　　甄士隐住在仁清巷。
回终

/-- error: 须先引入第二回 -/
#guard_msgs in
第三回　跳回
回终

第二回　接得上
◎　封氏来到大如州。
回终
example : «第二回».«终».«何在» .«封氏» = some .«大如州» := by decide +kernel

end HongLouMeng.«试»

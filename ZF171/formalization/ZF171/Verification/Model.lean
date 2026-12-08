module

public import ZF171.Interop.RegisterMachine.Tape.Decoder
public import ZF171.VM.TreeData

/-!
# The uploaded machine and its register program

The transition tree is a balanced lookup table for the exact attached 171-state
machine. The five path overrides and single instruction override are checked
against all 2,626 program counters in the decoder certificates.
-/

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData
open ZF171.Interop.RegisterMachine.Tape

open ZfcIndependentTm ZfcIndependentTm.VMCorrectness

def candidate : TM 171 where
  trans q b :=
    if q.val < 85 then
      if q.val < 42 then
        if q.val < 21 then
          if q.val < 10 then
            if q.val < 5 then
              if q.val < 2 then
                if q.val < 1 then
                  if b then .go true .L 158 else .go true .L 170
                else
                  if b then .go false .L 44 else .go true .R 3
              else
                if q.val < 3 then
                  if b then .go true .L 3 else .go false .R 28
                else
                  if q.val < 4 then
                    if b then .go false .R 5 else .go false .R 6
                  else
                    if b then .go true .L 1 else .go true .R 27
            else
              if q.val < 7 then
                if q.val < 6 then
                  if b then .go true .L 5 else .go false .R 4
                else
                  if b then .go true .R 6 else .go false .R 2
              else
                if q.val < 8 then
                  if b then .go true .L 7 else .go false .L 44
                else
                  if q.val < 9 then
                    if b then .go true .L 8 else .go false .L 7
                  else
                    if b then .go true .L 9 else .go false .L 8
          else
            if q.val < 15 then
              if q.val < 12 then
                if q.val < 11 then
                  if b then .go true .L 10 else .go false .L 9
                else
                  if b then .go true .L 11 else .go false .L 10
              else
                if q.val < 13 then
                  if b then .go true .L 12 else .go false .L 11
                else
                  if q.val < 14 then
                    if b then .go true .L 13 else .go false .L 12
                  else
                    if b then .go true .L 14 else .go false .L 13
            else
              if q.val < 18 then
                if q.val < 16 then
                  if b then .go true .L 15 else .go false .L 14
                else
                  if q.val < 17 then
                    if b then .go true .L 16 else .go false .L 15
                  else
                    if b then .go true .L 17 else .go false .L 2
              else
                if q.val < 19 then
                  if b then .go true .L 18 else .go false .L 17
                else
                  if q.val < 20 then
                    if b then .go true .L 19 else .go false .L 18
                  else
                    if b then .go true .L 20 else .go false .L 19
        else
          if q.val < 31 then
            if q.val < 26 then
              if q.val < 23 then
                if q.val < 22 then
                  if b then .go true .L 21 else .go false .L 20
                else
                  if b then .go true .L 22 else .go false .L 21
              else
                if q.val < 24 then
                  if b then .go true .L 23 else .go false .L 22
                else
                  if q.val < 25 then
                    if b then .go true .L 24 else .go false .L 23
                  else
                    if b then .go true .L 25 else .go false .L 24
            else
              if q.val < 28 then
                if q.val < 27 then
                  if b then .go true .L 26 else .go false .L 25
                else
                  if b then .go true .R 27 else .go false .R 167
              else
                if q.val < 29 then
                  if b then .go true .R 28 else .go true .R 29
                else
                  if q.val < 30 then
                    if b then .go false .R 167 else .go false .L 28
                  else
                    if b then .go true .L 161 else .go false .R 27
          else
            if q.val < 36 then
              if q.val < 33 then
                if q.val < 32 then
                  if b then .go true .L 32 else .go false .R 27
                else
                  if b then .go true .L 161 else .go false .L 106
              else
                if q.val < 34 then
                  if b then .go false .L 26 else .go true .R 152
                else
                  if q.val < 35 then
                    if b then .go false .L 23 else .go false .R 130
                  else
                    if b then .go true .L 43 else .go false .L 124
            else
              if q.val < 39 then
                if q.val < 37 then
                  if b then .go true .L 166 else .go false .L 166
                else
                  if q.val < 38 then
                    if b then .go true .L 36 else .go true .R 20
                  else
                    if b then .go true .L 128 else .go false .L 37
              else
                if q.val < 40 then
                  if b then .go true .L 164 else .go false .L 38
                else
                  if q.val < 41 then
                    if b then .go true .R 136 else .go false .L 144
                  else
                    if b then .go true .L 162 else .go false .L 168
      else
        if q.val < 63 then
          if q.val < 52 then
            if q.val < 47 then
              if q.val < 44 then
                if q.val < 43 then
                  if b then .go false .R 131 else .go true .R 125
                else
                  if b then .go false .L 22 else .go false .L 42
              else
                if q.val < 45 then
                  if b then .go true .L 44 else .go true .L 1
                else
                  if q.val < 46 then
                    if b then .go true .L 0 else .go false .L 160
                  else
                    if b then .go true .L 144 else .go false .L 158
            else
              if q.val < 49 then
                if q.val < 48 then
                  if b then .go true .L 45 else .go false .L 46
                else
                  if b then .go true .L 158 else .go false .L 149
              else
                if q.val < 50 then
                  if b then .go true .L 125 else .go false .L 48
                else
                  if q.val < 51 then
                    if b then .go true .L 41 else .go false .L 49
                  else
                    if b then .go true .L 168 else .go false .R 132
          else
            if q.val < 57 then
              if q.val < 54 then
                if q.val < 53 then
                  if b then .go false .L 10 else .go false .L 57
                else
                  if b then .go true .L 156 else .go false .L 40
              else
                if q.val < 55 then
                  if b then .go true .R 62 else .go false .L 168
                else
                  if q.val < 56 then
                    if b then .go true .L 54 else .go false .L 41
                  else
                    if b then .go true .L 102 else .go false .L 146
            else
              if q.val < 60 then
                if q.val < 58 then
                  if b then .go true .R 132 else .go false .L 39
                else
                  if q.val < 59 then
                    if b then .go true .L 57 else .go true .R 166
                  else
                    if b then .go true .L 39 else .go false .L 142
              else
                if q.val < 61 then
                  if b then .go true .R 66 else .go false .L 155
                else
                  if q.val < 62 then
                    if b then .go true .L 154 else .go false .L 145
                  else
                    if b then .go true .R 163 else .go false .L 77
        else
          if q.val < 74 then
            if q.val < 68 then
              if q.val < 65 then
                if q.val < 64 then
                  if b then .go true .L 156 else .go false .L 153
                else
                  if b then .go true .R 67 else .go false .L 60
              else
                if q.val < 66 then
                  if b then .go true .L 58 else .go false .L 64
                else
                  if q.val < 67 then
                    if b then .go true .L 168 else .go false .L 65
                  else
                    if b then .go true .L 137 else .go false .L 142
            else
              if q.val < 71 then
                if q.val < 69 then
                  if b then .go true .L 52 else .go false .L 146
                else
                  if q.val < 70 then
                    if b then .go true .L 68 else .go false .R 142
                  else
                    if b then .go true .L 132 else .go false .L 141
              else
                if q.val < 72 then
                  if b then .go true .L 141 else .go false .L 70
                else
                  if q.val < 73 then
                    if b then .go true .L 142 else .go false .L 71
                  else
                    if b then .go true .L 155 else .go false .L 59
          else
            if q.val < 79 then
              if q.val < 76 then
                if q.val < 75 then
                  if b then .go true .L 73 else .go false .L 57
                else
                  if b then .go true .L 64 else .go false .L 39
              else
                if q.val < 77 then
                  if b then .go true .R 139 else .go false .L 165
                else
                  if q.val < 78 then
                    if b then .go true .L 143 else .go false .R 72
                  else
                    if b then .go true .R 75 else .go false .R 53
            else
              if q.val < 82 then
                if q.val < 80 then
                  if b then .go true .L 155 else .go false .L 76
                else
                  if q.val < 81 then
                    if b then .go true .L 78 else .go false .L 79
                  else
                    if b then .go true .R 75 else .go false .L 155
              else
                if q.val < 83 then
                  if b then .go true .L 81 else .go false .L 43
                else
                  if q.val < 84 then
                    if b then .go true .L 82 else .go false .L 47
                  else
                    if b then .go true .L 138 else .go false .L 83
    else
      if q.val < 128 then
        if q.val < 106 then
          if q.val < 95 then
            if q.val < 90 then
              if q.val < 87 then
                if q.val < 86 then
                  if b then .go true .L 62 else .go false .L 163
                else
                  if b then .go true .L 74 else .go false .L 85
              else
                if q.val < 88 then
                  if b then .go true .L 72 else .go false .L 86
                else
                  if q.val < 89 then
                    if b then .go true .L 138 else .go false .L 87
                  else
                    if b then .go true .L 151 else .go false .L 88
            else
              if q.val < 92 then
                if q.val < 91 then
                  if b then .go true .L 66 else .go false .L 89
                else
                  if b then .go true .L 63 else .go false .L 90
              else
                if q.val < 93 then
                  if b then .go true .L 61 else .go false .L 91
                else
                  if q.val < 94 then
                    if b then .go true .R 151 else .go false .L 92
                  else
                    if b then .go true .L 56 else .go false .L 93
          else
            if q.val < 100 then
              if q.val < 97 then
                if q.val < 96 then
                  if b then .go true .L 157 else .go false .L 94
                else
                  if b then .go true .L 55 else .go false .L 95
              else
                if q.val < 98 then
                  if b then .go true .L 53 else .go false .L 96
                else
                  if q.val < 99 then
                    if b then .go false .L 22 else .go false .L 97
                  else
                    if b then .go true .L 98 else .go false .L 50
            else
              if q.val < 103 then
                if q.val < 101 then
                  if b then .go true .L 99 else .go true .R 133
                else
                  if q.val < 102 then
                    if b then .go false .L 22 else .go false .L 100
                  else
                    if b then .go true .R 140 else .go false .L 130
              else
                if q.val < 104 then
                  if b then .go true .L 101 else .go false .L 102
                else
                  if q.val < 105 then
                    if b then .go true .L 136 else .go false .L 103
                  else
                    if b then .go true .L 104 else .go false .R 118
        else
          if q.val < 117 then
            if q.val < 111 then
              if q.val < 108 then
                if q.val < 107 then
                  if b then .go true .L 121 else .go false .L 105
                else
                  if b then .go false .L 28 else .go true .R 107
              else
                if q.val < 109 then
                  if b then .go true .L 133 else .go true .R 107
                else
                  if q.val < 110 then
                    if b then .go false .R 26 else .go false .L 108
                  else
                    if b then .go true .L 109 else .go true .R 33
            else
              if q.val < 114 then
                if q.val < 112 then
                  if b then .go true .L 124 else .go false .L 108
                else
                  if q.val < 113 then
                    if b then .go true .L 33 else .go false .L 160
                  else
                    if b then .go false .R 21 else .go true .R 9
              else
                if q.val < 115 then
                  if b then .go false .R 19 else .go false .L 135
                else
                  if q.val < 116 then
                    if b then .go false .L 40 else .go false .L 116
                  else
                    if b then .go true .L 117 else .go true .L 14
          else
            if q.val < 122 then
              if q.val < 119 then
                if q.val < 118 then
                  if b then .go false .L 119 else .go false .L 118
                else
                  if b then .go false .R 26 else .go false .L 42
              else
                if q.val < 120 then
                  if b then .go true .R 110 else .go true .R 107
                else
                  if q.val < 121 then
                    if b then .go true .L 158 else .halt false .L
                  else
                    if b then .go true .L 120 else .go false .L 78
            else
              if q.val < 125 then
                if q.val < 123 then
                  if b then .go false .L 21 else .go false .L 135
                else
                  if q.val < 124 then
                    if b then .go true .L 122 else .go false .L 133
                  else
                    if b then .go true .R 130 else .go true .R 134
              else
                if q.val < 126 then
                  if b then .go false .L 20 else .go true .L 16
                else
                  if q.val < 127 then
                    if b then .go true .L 33 else .go false .L 125
                  else
                    if b then .go true .L 126 else .go true .L 26
      else
        if q.val < 149 then
          if q.val < 138 then
            if q.val < 133 then
              if q.val < 130 then
                if q.val < 129 then
                  if b then .go false .L 10 else .go false .L 127
                else
                  if b then .go true .R 39 else .go false .L 113
              else
                if q.val < 131 then
                  if b then .go true .L 118 else .go false .L 144
                else
                  if q.val < 132 then
                    if b then .go true .R 4 else .go false .R 12
                  else
                    if b then .go true .L 56 else .go false .L 166
            else
              if q.val < 135 then
                if q.val < 134 then
                  if b then .go true .R 112 else .go true .R 131
                else
                  if b then .go true .R 27 else .go false .R 14
              else
                if q.val < 136 then
                  if b then .go true .L 112 else .go true .R 125
                else
                  if q.val < 137 then
                    if b then .go true .L 115 else .go false .L 162
                  else
                    if b then .go true .L 39 else .go false .R 74
          else
            if q.val < 143 then
              if q.val < 140 then
                if q.val < 139 then
                  if b then .go true .L 146 else .go false .L 57
                else
                  if b then .go true .L 150 else .go false .L 80
              else
                if q.val < 141 then
                  if b then .go true .L 93 else .go false .L 49
                else
                  if q.val < 142 then
                    if b then .go true .R 96 else .go false .L 69
                  else
                    if b then .go true .R 54 else .go false .L 157
            else
              if q.val < 146 then
                if q.val < 144 then
                  if b then .go true .R 168 else .go false .L 35
                else
                  if q.val < 145 then
                    if b then .go true .R 147 else .go true .L 15
                  else
                    if b then .go true .L 56 else .go false .L 156
              else
                if q.val < 147 then
                  if b then .go true .L 143 else .go false .L 39
                else
                  if q.val < 148 then
                    if b then .go true .L 34 else .go false .L 33
                  else
                    if b then .go true .L 76 else .go false .L 58
        else
          if q.val < 160 then
            if q.val < 154 then
              if q.val < 151 then
                if q.val < 150 then
                  if b then .go true .L 169 else .go false .L 147
                else
                  if b then .go true .R 138 else .go false .L 148
              else
                if q.val < 152 then
                  if b then .go true .R 138 else .go false .L 67
                else
                  if q.val < 153 then
                    if b then .go true .R 170 else .go false .R 15
                  else
                    if b then .go true .R 89 else .go false .L 154
            else
              if q.val < 157 then
                if q.val < 155 then
                  if b then .go true .R 68 else .go false .L 60
                else
                  if q.val < 156 then
                    if b then .go true .L 169 else .go false .L 52
                  else
                    if b then .go true .R 132 else .go false .L 51
              else
                if q.val < 158 then
                  if b then .go true .R 66 else .go false .R 132
                else
                  if q.val < 159 then
                    if b then .go true .L 110 else .go false .L 111
                  else
                    if b then .go true .R 167 else .go false .R 167
          else
            if q.val < 165 then
              if q.val < 162 then
                if q.val < 161 then
                  if b then .go true .R 129 else .go true .L 16
                else
                  if b then .go true .L 31 else .go false .R 27
              else
                if q.val < 163 then
                  if b then .go true .L 123 else .go false .L 124
                else
                  if q.val < 164 then
                    if b then .go true .L 139 else .go false .L 84
                  else
                    if b then .go true .L 114 else .go false .L 113
            else
              if q.val < 168 then
                if q.val < 166 then
                  if b then .go true .L 77 else .go false .L 75
                else
                  if q.val < 167 then
                    if b then .go false .L 10 else .go true .R 166
                  else
                    if b then .go true .R 159 else .go false .L 30
              else
                if q.val < 169 then
                  if b then .go true .L 149 else .go false .L 39
                else
                  if q.val < 170 then
                    if b then .go true .L 160 else .go false .L 129
                  else
                    if b then .go true .R 113 else .go false .L 62

/-- The root, register selectors, and return scanners used by the uploaded table. -/
def hardware : LeftShiftArithHW 171 registerCount where
  root := ⟨106, by decide⟩
  copy0 := ⟨44, by decide⟩
  copy1 := ⟨1, by decide⟩
  delBegin := ⟨2, by decide⟩
  delTest := ⟨3, by decide⟩
  retS := ⟨5, by decide⟩
  retZ := ⟨6, by decide⟩
  gateArith := ⟨4, by decide⟩
  readSuccess := ⟨27, by decide⟩
  readZero := ⟨28, by decide⟩
  chainI := fun j => match j with
    | 0 => ⟨44, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨9, by decide⟩
    | 4 => ⟨10, by decide⟩
    | 5 => ⟨11, by decide⟩
    | 6 => ⟨12, by decide⟩
    | 7 => ⟨13, by decide⟩
    | 8 => ⟨14, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨16, by decide⟩
    | _ => ⟨44, by decide⟩
  chainD := fun j => match j with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨17, by decide⟩
    | 2 => ⟨18, by decide⟩
    | 3 => ⟨19, by decide⟩
    | 4 => ⟨20, by decide⟩
    | 5 => ⟨21, by decide⟩
    | 6 => ⟨22, by decide⟩
    | 7 => ⟨23, by decide⟩
    | 8 => ⟨24, by decide⟩
    | 9 => ⟨25, by decide⟩
    | 10 => ⟨26, by decide⟩
    | _ => ⟨2, by decide⟩
  winWidth := 39
  homeGuard := [false, true, true, true, true, true, true, false]


/-- Encoding inside the 39-cell decoder window. The first bit is at the root. -/
def path (pc : Fin registerProgramSize) : List Bool :=
  match pc.val with
  | 22 => [true, false, false, false, true, false, false, true]
  | 23 => [true, false, false, false, true, false, true]
  | 24 => [true, false, false, false, true, false, true, true]
  | 25 => [true, false, false, false, true, false, true, true, true]
  | 27 => [true, false, false, false, true]
  | _ => registerSitePath pc

/-- Register 7 is selected by the changed leaf in the source DAG. -/
abbrev program := inlineRegisterProgram

/-- Registers on first entry to the regular proof-search decoder. -/
def bootState : RMState registerCount registerProgramSize :=
  ⟨12, fun r => [0, 2, 3, 0, 0, 0, 0, 6, 0].getD (logicalRegister r).val 0⟩

def bootFrame : ZConfig 171 :=
  hardware.frameZConfig path (-8) [] bootState.pc bootState.regs 0

theorem arithmetic_valid : hardware.checkArithHW candidate = true := by decide +kernel

end ZF171.Verification

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Chain
import Blocks

namespace E677

-- Each step extends an initial segment by one checked block.
theorem allChecked : check allRow 377 = true := by
  have h0 : check allRow 0 = true := rfl
  have h8 : check allRow 8 = true := appendChecked 0 8 allRow h0 block_0
  have h16 : check allRow 16 = true := appendChecked 8 8 allRow h8 block_8
  have h24 : check allRow 24 = true := appendChecked 16 8 allRow h16 block_16
  have h32 : check allRow 32 = true := appendChecked 24 8 allRow h24 block_24
  have h40 : check allRow 40 = true := appendChecked 32 8 allRow h32 block_32
  have h48 : check allRow 48 = true := appendChecked 40 8 allRow h40 block_40
  have h56 : check allRow 56 = true := appendChecked 48 8 allRow h48 block_48
  have h64 : check allRow 64 = true := appendChecked 56 8 allRow h56 block_56
  have h72 : check allRow 72 = true := appendChecked 64 8 allRow h64 block_64
  have h80 : check allRow 80 = true := appendChecked 72 8 allRow h72 block_72
  have h88 : check allRow 88 = true := appendChecked 80 8 allRow h80 block_80
  have h96 : check allRow 96 = true := appendChecked 88 8 allRow h88 block_88
  have h104 : check allRow 104 = true := appendChecked 96 8 allRow h96 block_96
  have h112 : check allRow 112 = true := appendChecked 104 8 allRow h104 block_104
  have h120 : check allRow 120 = true := appendChecked 112 8 allRow h112 block_112
  have h128 : check allRow 128 = true := appendChecked 120 8 allRow h120 block_120
  have h136 : check allRow 136 = true := appendChecked 128 8 allRow h128 block_128
  have h144 : check allRow 144 = true := appendChecked 136 8 allRow h136 block_136
  have h152 : check allRow 152 = true := appendChecked 144 8 allRow h144 block_144
  have h160 : check allRow 160 = true := appendChecked 152 8 allRow h152 block_152
  have h168 : check allRow 168 = true := appendChecked 160 8 allRow h160 block_160
  have h176 : check allRow 176 = true := appendChecked 168 8 allRow h168 block_168
  have h184 : check allRow 184 = true := appendChecked 176 8 allRow h176 block_176
  have h192 : check allRow 192 = true := appendChecked 184 8 allRow h184 block_184
  have h200 : check allRow 200 = true := appendChecked 192 8 allRow h192 block_192
  have h208 : check allRow 208 = true := appendChecked 200 8 allRow h200 block_200
  have h216 : check allRow 216 = true := appendChecked 208 8 allRow h208 block_208
  have h224 : check allRow 224 = true := appendChecked 216 8 allRow h216 block_216
  have h232 : check allRow 232 = true := appendChecked 224 8 allRow h224 block_224
  have h240 : check allRow 240 = true := appendChecked 232 8 allRow h232 block_232
  have h248 : check allRow 248 = true := appendChecked 240 8 allRow h240 block_240
  have h256 : check allRow 256 = true := appendChecked 248 8 allRow h248 block_248
  have h264 : check allRow 264 = true := appendChecked 256 8 allRow h256 block_256
  have h272 : check allRow 272 = true := appendChecked 264 8 allRow h264 block_264
  have h280 : check allRow 280 = true := appendChecked 272 8 allRow h272 block_272
  have h288 : check allRow 288 = true := appendChecked 280 8 allRow h280 block_280
  have h296 : check allRow 296 = true := appendChecked 288 8 allRow h288 block_288
  have h304 : check allRow 304 = true := appendChecked 296 8 allRow h296 block_296
  have h312 : check allRow 312 = true := appendChecked 304 8 allRow h304 block_304
  have h320 : check allRow 320 = true := appendChecked 312 8 allRow h312 block_312
  have h328 : check allRow 328 = true := appendChecked 320 8 allRow h320 block_320
  have h336 : check allRow 336 = true := appendChecked 328 8 allRow h328 block_328
  have h344 : check allRow 344 = true := appendChecked 336 8 allRow h336 block_336
  have h352 : check allRow 352 = true := appendChecked 344 8 allRow h344 block_344
  have h360 : check allRow 360 = true := appendChecked 352 8 allRow h352 block_352
  have h368 : check allRow 368 = true := appendChecked 360 8 allRow h360 block_360
  have h376 : check allRow 376 = true := appendChecked 368 8 allRow h368 block_368
  have h377 : check allRow 377 = true := appendChecked 376 1 allRow h376 block_376
  exact h377

/-- The order-377 multiplication table satisfies Equation 677 on all pairs. -/
theorem eq677 : ∀ x y : Fin 377, x = op y (op x (op (op y x) y)) := finish allChecked

/-- A finite counterexample to the implication in Equational Theories problem 8.1. -/
theorem counterexample :
    ∃ f : Fin 377 → Fin 377 → Fin 377,
      (∀ x y, x = f y (f x (f (f y x) y))) ∧
      ¬ (∀ x, x = f (f (f x x) x) x) :=
  ⟨op, eq677, not255⟩

/-- Negation of the claimed implication, parametrized by the underlying finite cardinal. -/
theorem refutation :
    ¬ (∀ (n : Nat) (f : Fin n → Fin n → Fin n),
      (∀ x y, x = f y (f x (f (f y x) y))) →
      ∀ x, x = f (f (f x x) x) x) :=
  fun h => not255 (h 377 op eq677)

#print axioms allChecked
#print axioms eq677
#print axioms counterexample
#print axioms refutation
end E677

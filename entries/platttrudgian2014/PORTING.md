# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs: 28 files, those holding a
declaration the compared theorems use, taken from the lab tree of 2026-12-27, commit
d637225fda54118da623a05e837c37664d557926. Imports are reduced to the files kept. Platt and Trudgian
2014, the bound for λ under GRH. Binary Goldbach is open; nothing here claims it.

## Files shared with earlier entries

None. All 28 files are new in this repository.


## Files new in this repository

Converted from the lab: the module header, the removal of `#print` lines, `private` dropped from
definitions that public statements use, and the changes listed below.

* `PlattTrudgian2014/CosineTransfer125`
* `PlattTrudgian2014/Decomp125`
* `PlattTrudgian2014/Decomp281a`
* `PlattTrudgian2014/Decomp380a`
* `PlattTrudgian2014/Decomp380b`
* `PlattTrudgian2014/Decomp421a`
* `PlattTrudgian2014/Decomp421b`
* `PlattTrudgian2014/HalfBridge421`
* `PlattTrudgian2014/Lambda`
* `PlattTrudgian2014/LambdaBlocks`
* `PlattTrudgian2014/LambdaBounds`
* `PlattTrudgian2014/LambdaDirections`
* `PlattTrudgian2014/LambdaMoment`
* `PlattTrudgian2014/LambdaPrintedFalse`
* `PlattTrudgian2014/LambdaThreshold`
* `PlattTrudgian2014/LambdaWeak`
* `PlattTrudgian2014/Mixed421`
* `PlattTrudgian2014/NormBridge421`
* `PlattTrudgian2014/PRSavings`
* `PlattTrudgian2014/Perron125`
* `PlattTrudgian2014/Polynomial125`
* `PlattTrudgian2014/Pressure125`
* `PlattTrudgian2014/RealMoments380`
* `PlattTrudgian2014/Scalars380`
* `PlattTrudgian2014/Taylor380`
* `PlattTrudgian2014/Transfer380`
* `PlattTrudgian2014/TransferBridge380`
* `PlattTrudgian2014/TransferIteration125`

## Changes to new files

The bounds that the lab cites without proof in `PlattTrudgian2014/Lambda` and one unproved step in
`Decomp125` are removed, with four statements derived from them. None of the kept proofs used them.

## Who wrote the code

AI agents wrote all lab Lean code. By the lab's commit history and file
headers, Claude, Anthropic, wrote the definitions in `Lambda` and `LambdaPrintedFalse`, and Codex,
OpenAI, wrote `Decomp281a`, task 281. The lab's AI agents wrote the other files; the task numbers in
the names, 125, 380 and 421, are the lab's, and `PRSavings`, `LambdaBlocks`, `LambdaBounds`,
`LambdaDirections`, `LambdaMoment`, `LambdaThreshold` and `LambdaWeak` are from its task 66. The
history does not name the agent for those tasks. No file is ported from another project.

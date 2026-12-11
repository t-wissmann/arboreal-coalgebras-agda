## Arboreal Coalgebras
A collection of formalized results regarding coalgebras and arboreal categories.

The file `src/Main-Results.agda` wires major results together.

## Compilation instructions

Requirements:

* Agda
* agda-categories
* agda-stdlib

Then, you can check the main results via:

```
mkdir -p html/
agda --html-dir=html/ --html src/Main-Results.agda
```


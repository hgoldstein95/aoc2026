// Point at a phrase in the notes to highlight the matching part in the other language.
for (const block of document.querySelectorAll(".matched")) {
  const highlight = (event) => {
    const match = event.type === "pointerleave" ? null : event.target.closest("[data-match]")?.dataset.match;
    for (const part of block.querySelectorAll("[data-match]")) part.classList.toggle("on", part.dataset.match === match);
  };
  block.addEventListener("pointerover", highlight);
  block.addEventListener("pointerleave", highlight);
}
